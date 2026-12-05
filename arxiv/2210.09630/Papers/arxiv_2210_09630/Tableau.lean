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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2210_09630.Subformulas

/-!
# Two-Dimensional Hybrid Product Logic: Internalized Tableau Calculi

This module formalizes the internalized tableau calculi for HPL, HdPL, decreasing-frame HdPL
($\mathbf{TAB}+Dec$), and the repaired decreasing-frame calculus
($\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$): node states (`TabEntry`, `TableauNode`),
single-step expansion (`Step`), rooted prefix derivation trees (`IsDerivationTableau`,
`IsMaximalTableau`), branches (`BranchPath`, `IsBranch`, `IsMaximalBranch`, `BranchSet`,
`BranchFormulas`), provability (`Provable`, `SequentProvable`), branch finiteness for closed
tableaux (`closedTableau_branches_finite`), linear chain tableaux (`chainTableau`), and an
explicit closed $\mathbf{TAB}+Dec$ tableau for `AxDec` (`provable_tabDec_axDec`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.HybridCalculus`,
  `Papers.«arxiv-2210.09630».HplFormula.TabEntry`,
  `Papers.«arxiv-2210.09630».HplFormula.TableauNode`,
  `Papers.«arxiv-2210.09630».HplFormula.appendNew`,
  `Papers.«arxiv-2210.09630».HplFormula.IsClosedEntries`: calculi, entries, and node closure.
- `Papers.«arxiv-2210.09630».HplFormula.Step`: single-step tableau rule relation for `.hpl`,
  `.hdpl`, `.tabDec`, and `.tabDecBridge`.
- `Papers.«arxiv-2210.09630».HplFormula.IsDerivationTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.IsMaximalTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.BranchPath`,
  `Papers.«arxiv-2210.09630».HplFormula.IsBranch`,
  `Papers.«arxiv-2210.09630».HplFormula.IsMaximalBranch`,
  `Papers.«arxiv-2210.09630».HplFormula.BranchSet`,
  `Papers.«arxiv-2210.09630».HplFormula.BranchFormulas`,
  `Papers.«arxiv-2210.09630».HplFormula.IsClosedBranch`,
  `Papers.«arxiv-2210.09630».HplFormula.IsClosedTableau`,
  `Papers.«arxiv-2210.09630».HplFormula.Provable`,
  `Papers.«arxiv-2210.09630».HplFormula.SequentProvable`: derivation trees, branches, and
  provability.
- `Papers.«arxiv-2210.09630».HplFormula.closedTableau_branches_finite`: every maximal branch of a
  closed tableau is finite.
- `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_iff`,
  `Papers.«arxiv-2210.09630».HplFormula.provable_iff_exists_isMaximalTableau`: explicit
  fresh-nominal sequent provability and maximal-tableau characterizations.
- `Papers.«arxiv-2210.09630».HplFormula.provable_tabDec_axDec`: explicit closed $\mathbf{TAB}+Dec$
  tableau for `AxDec`.

## Source correspondence

- `main.tex` (`\label{sectableau}`, `\label{deftableau}`,
  `\label{defclose}`, `\label{defrules}`, `\label{figrules}`, `\label{remsquare}`, Def. 3.5,
  `\label{lemsound3}`, `\label{secHdPL}`, `\label{subsecinc}`, Example 6.15,
  `\label{figdectab}`): all declarations in this module correspond directly to Sections 3, 4,
  and 6 of the source.

## Formalization notes

1. `deftableau` prose describes a tableau as a "well-founded tree", whereas Subsection 7.1
   (`\label{figinftableau}`) constructs an open HPL tableau with an infinite branch. We model a
   tableau as a prefix derivation tree `List Bool → Option (TableauNode P N₁ N₂)` permitting
   infinite open branches, and prove in `closedTableau_branches_finite` (`lemsound3`) that every
   maximal branch of a closed tableau is finite.
2. In Subsection 6.4 (Theorem 6.18), $\mathbf{TAB}+Dec$ is incomplete for decreasing d-product
   frames because accessibility-tagged `@_i ◇₁ j` and `@_j k` (`[Id₁]` blocked on
   accessibility premises) cannot derive `@_i ◇₁ k` (e.g. for `Ψ_Dec`). We include
   `.tabDecBridge` with `Step.bridge1`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section CalculiAndNodes

/-- Hybrid tableau calculi formalized in this development: HPL (`hpl`), HdPL (`hdpl`),
$\mathbf{TAB}+Dec$ (`tabDec`), and the repaired decreasing-frame calculus (`tabDecBridge`). -/
inductive HybridCalculus : Type
  | hpl
  | hdpl
  | tabDec
  | tabDecBridge
  deriving DecidableEq

/-- An entry on a tableau branch, pairing a formula with a flag indicating whether it was
introduced as an accessibility formula. -/
@[ext]
structure TabEntry (P : Type u) (N₁ : Type v) (N₂ : Type w) : Type (max u v w) where
  /-- The formula stored in this entry. -/
  formula : HplFormula P N₁ N₂
  /-- `true` when this entry was introduced as an accessibility formula. -/
  isAcc : Bool := false
  deriving DecidableEq

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Predicate asserting that some entry in `l` carries the formula `φ` (with either accessibility
flag). -/
def TabEntry.hasFormula (l : List (TabEntry P N₁ N₂)) (φ : HplFormula P N₁ N₂) : Prop :=
  ∃ e ∈ l, e.formula = φ

/-- Definitional expansion of `TabEntry.hasFormula`. -/
lemma TabEntry.hasFormula_def (l : List (TabEntry P N₁ N₂)) (φ : HplFormula P N₁ N₂) :
    TabEntry.hasFormula l φ = (∃ e ∈ l, e.formula = φ) := rfl

/-- Membership characterization for `TabEntry.hasFormula` in terms of `⟨φ, acc⟩ ∈ l`. -/
@[simp, grind =]
theorem TabEntry.hasFormula_iff {l : List (TabEntry P N₁ N₂)} {φ : HplFormula P N₁ N₂} :
    TabEntry.hasFormula l φ ↔ ∃ acc, ⟨φ, acc⟩ ∈ l :=
  ⟨fun ⟨⟨_, acc⟩, h, rfl⟩ ↦ ⟨acc, h⟩, fun ⟨acc, h⟩ ↦ ⟨⟨φ, acc⟩, h, rfl⟩⟩

/-- Entry membership implies `TabEntry.hasFormula`. -/
theorem TabEntry.hasFormula.of_mem {l : List (TabEntry P N₁ N₂)} {e : TabEntry P N₁ N₂}
    (he : e ∈ l) : TabEntry.hasFormula l e.formula := ⟨e, he, rfl⟩

/-- Monotonicity of `TabEntry.hasFormula` under entry-list inclusion. -/
theorem TabEntry.hasFormula.mono {l₁ l₂ : List (TabEntry P N₁ N₂)} (hsub : ∀ e ∈ l₁, e ∈ l₂)
    {φ : HplFormula P N₁ N₂} (h : TabEntry.hasFormula l₁ φ) : TabEntry.hasFormula l₂ φ :=
  let ⟨e, he, hf⟩ := h; ⟨e, hsub e he, hf⟩

/-- No formula occurs in the empty entry list. -/
theorem TabEntry.hasFormula_nil {φ : HplFormula P N₁ N₂} :
    ¬ TabEntry.hasFormula ([] : List (TabEntry P N₁ N₂)) φ := by simp [hasFormula_iff]

/-- Characterization of `TabEntry.hasFormula` on a cons list. -/
theorem TabEntry.hasFormula_cons {e : TabEntry P N₁ N₂} {l : List (TabEntry P N₁ N₂)}
    {φ : HplFormula P N₁ N₂} :
    TabEntry.hasFormula (e :: l) φ ↔ e.formula = φ ∨ TabEntry.hasFormula l φ := by
  simp only [TabEntry.hasFormula_def, List.mem_cons, exists_eq_or_imp]

/-- Characterization of `TabEntry.hasFormula` on an appended list. -/
theorem TabEntry.hasFormula_append {l₁ l₂ : List (TabEntry P N₁ N₂)}
    {φ : HplFormula P N₁ N₂} :
    TabEntry.hasFormula (l₁ ++ l₂) φ ↔ TabEntry.hasFormula l₁ φ ∨ TabEntry.hasFormula l₂ φ := by
  simp only [TabEntry.hasFormula_def, List.mem_append, or_and_right, exists_or]

/-- Set of first-dimension nominals occurring across all entries of `l`. -/
def branchNoms1 (l : List (TabEntry P N₁ N₂)) : Set N₁ := { i | ∃ e ∈ l, i ∈ e.formula.noms1 }

/-- Definitional expansion of `branchNoms1`. -/
lemma branchNoms1_def (l : List (TabEntry P N₁ N₂)) :
    branchNoms1 l = { i | ∃ e ∈ l, i ∈ e.formula.noms1 } := rfl

/-- Membership characterization for `branchNoms1`. -/
@[simp, grind =] theorem mem_branchNoms1 {l : List (TabEntry P N₁ N₂)} {i : N₁} :
    i ∈ branchNoms1 l ↔ ∃ e ∈ l, i ∈ e.formula.noms1 := Iff.rfl

/-- The empty entry list contains no first-dimension nominals. -/
@[simp] theorem branchNoms1_nil :
    branchNoms1 ([] : List (TabEntry P N₁ N₂)) = ∅ := by ext i; simp

/-- Cons expansion of `branchNoms1`. -/
@[simp] theorem branchNoms1_cons (e : TabEntry P N₁ N₂) (l : List (TabEntry P N₁ N₂)) :
    branchNoms1 (e :: l) = e.formula.noms1 ∪ branchNoms1 l := by ext i; simp

/-- Append expansion of `branchNoms1`. -/
@[simp] theorem branchNoms1_append (l₁ l₂ : List (TabEntry P N₁ N₂)) :
    branchNoms1 (l₁ ++ l₂) = branchNoms1 l₁ ∪ branchNoms1 l₂ := by
  ext i; simp [or_and_right, exists_or]

/-- Every entry list contains only finitely many first-dimension nominals. -/
theorem branchNoms1_finite (l : List (TabEntry P N₁ N₂)) : (branchNoms1 l).Finite := by
  induction l with
  | nil => rw [branchNoms1_nil]; exact Set.finite_empty
  | cons e tl ih => rw [branchNoms1_cons]; exact e.formula.noms1_finite.union ih

/-- Monotonicity of `branchNoms1` under entry-list inclusion. -/
theorem branchNoms1_mono {l₁ l₂ : List (TabEntry P N₁ N₂)} (hsub : ∀ e ∈ l₁, e ∈ l₂) :
    branchNoms1 l₁ ⊆ branchNoms1 l₂ := fun _ ⟨e, he, hin⟩ ↦ ⟨e, hsub e he, hin⟩

/-- Set of second-dimension nominals occurring across all entries of `l`. -/
def branchNoms2 (l : List (TabEntry P N₁ N₂)) : Set N₂ := { a | ∃ e ∈ l, a ∈ e.formula.noms2 }

/-- Definitional expansion of `branchNoms2`. -/
lemma branchNoms2_def (l : List (TabEntry P N₁ N₂)) :
    branchNoms2 l = { a | ∃ e ∈ l, a ∈ e.formula.noms2 } := rfl

/-- Membership characterization for `branchNoms2`. -/
@[simp, grind =] theorem mem_branchNoms2 {l : List (TabEntry P N₁ N₂)} {a : N₂} :
    a ∈ branchNoms2 l ↔ ∃ e ∈ l, a ∈ e.formula.noms2 := Iff.rfl

/-- The empty entry list contains no second-dimension nominals. -/
@[simp] theorem branchNoms2_nil :
    branchNoms2 ([] : List (TabEntry P N₁ N₂)) = ∅ := by ext a; simp

/-- Cons expansion of `branchNoms2`. -/
@[simp] theorem branchNoms2_cons (e : TabEntry P N₁ N₂) (l : List (TabEntry P N₁ N₂)) :
    branchNoms2 (e :: l) = e.formula.noms2 ∪ branchNoms2 l := by ext a; simp

/-- Append expansion of `branchNoms2`. -/
@[simp] theorem branchNoms2_append (l₁ l₂ : List (TabEntry P N₁ N₂)) :
    branchNoms2 (l₁ ++ l₂) = branchNoms2 l₁ ∪ branchNoms2 l₂ := by
  ext a; simp [or_and_right, exists_or]

/-- Every entry list contains only finitely many second-dimension nominals. -/
theorem branchNoms2_finite (l : List (TabEntry P N₁ N₂)) : (branchNoms2 l).Finite := by
  induction l with
  | nil => rw [branchNoms2_nil]; exact Set.finite_empty
  | cons e tl ih => rw [branchNoms2_cons]; exact e.formula.noms2_finite.union ih

/-- Monotonicity of `branchNoms2` under entry-list inclusion. -/
theorem branchNoms2_mono {l₁ l₂ : List (TabEntry P N₁ N₂)} (hsub : ∀ e ∈ l₁, e ∈ l₂) :
    branchNoms2 l₁ ⊆ branchNoms2 l₂ := fun _ ⟨e, he, hae⟩ ↦ ⟨e, hsub e he, hae⟩

/-- State at a node of a tableau derivation tree: accumulated entries together with lists of
already-expanded $\diamondsuit_1$- and $\diamondsuit_2$-formulas enforcing single-use expansion. -/
@[ext]
structure TableauNode (P : Type u) (N₁ : Type v) (N₂ : Type w) : Type (max u v w) where
  /-- Entries accumulated along the branch up to this node. -/
  entries : List (TabEntry P N₁ N₂)
  /-- Formulas already expanded by $[\diamondsuit_1]$ on this branch. -/
  expandedDia1 : List (HplFormula P N₁ N₂) := []
  /-- Formulas already expanded by $[\diamondsuit_2]$ or $[\diamondsuit_2^d]$ on this branch. -/
  expandedDia2 : List (HplFormula P N₁ N₂) := []
  deriving DecidableEq

/-- Appends new entries `es` to `nd.entries`, preserving `expandedDia1` and `expandedDia2`. -/
def appendNew (nd : TableauNode P N₁ N₂) (es : List (TabEntry P N₁ N₂)) : TableauNode P N₁ N₂ :=
  ⟨nd.entries ++ es, nd.expandedDia1, nd.expandedDia2⟩

/-- Definitional expansion of `appendNew`. -/
lemma appendNew_def (nd : TableauNode P N₁ N₂) (es : List (TabEntry P N₁ N₂)) :
    appendNew nd es = ⟨nd.entries ++ es, nd.expandedDia1, nd.expandedDia2⟩ := rfl

/-- Entries field of `appendNew`. -/
@[simp, grind =] theorem appendNew_entries (nd : TableauNode P N₁ N₂)
    (es : List (TabEntry P N₁ N₂)) : (appendNew nd es).entries = nd.entries ++ es := rfl

/-- First-dimension expanded diamond list of `appendNew`. -/
@[simp, grind =] theorem appendNew_expandedDia1 (nd : TableauNode P N₁ N₂)
    (es : List (TabEntry P N₁ N₂)) : (appendNew nd es).expandedDia1 = nd.expandedDia1 := rfl

/-- Second-dimension expanded diamond list of `appendNew`. -/
@[simp, grind =] theorem appendNew_expandedDia2 (nd : TableauNode P N₁ N₂)
    (es : List (TabEntry P N₁ N₂)) : (appendNew nd es).expandedDia2 = nd.expandedDia2 := rfl

/-- Associativity of `appendNew`. -/
@[simp] theorem appendNew_appendNew (nd : TableauNode P N₁ N₂)
    (es₁ es₂ : List (TabEntry P N₁ N₂)) :
    appendNew (appendNew nd es₁) es₂ = appendNew nd (es₁ ++ es₂) := by
  ext <;> simp [List.append_assoc]

/-- Closure predicate on an entry list: contains `@_i @_a φ` and `@_i @_a ¬φ`, `@_i φ` and
`@_i ¬φ`, or `@_a φ` and `@_a ¬φ`. -/
def IsClosedEntries (l : List (TabEntry P N₁ N₂)) : Prop :=
  (∃ i a φ, TabEntry.hasFormula l (.at1 i (.at2 a φ)) ∧
      TabEntry.hasFormula l (.at1 i (.at2 a (.neg φ)))) ∨
    (∃ i φ, TabEntry.hasFormula l (.at1 i φ) ∧ TabEntry.hasFormula l (.at1 i (.neg φ))) ∨
    (∃ a φ, TabEntry.hasFormula l (.at2 a φ) ∧ TabEntry.hasFormula l (.at2 a (.neg φ)))

/-- Definitional expansion of `IsClosedEntries`. -/
lemma isClosedEntries_def (l : List (TabEntry P N₁ N₂)) :
    IsClosedEntries l = ((∃ i a φ, TabEntry.hasFormula l (.at1 i (.at2 a φ)) ∧
        TabEntry.hasFormula l (.at1 i (.at2 a (.neg φ)))) ∨
      (∃ i φ, TabEntry.hasFormula l (.at1 i φ) ∧ TabEntry.hasFormula l (.at1 i (.neg φ))) ∨
      (∃ a φ, TabEntry.hasFormula l (.at2 a φ) ∧ TabEntry.hasFormula l (.at2 a (.neg φ)))) := rfl

/-- Monotonicity of `IsClosedEntries` under entry-list inclusion. -/
theorem IsClosedEntries.mono {l₁ l₂ : List (TabEntry P N₁ N₂)} (hsub : ∀ e ∈ l₁, e ∈ l₂)
    (h : IsClosedEntries l₁) : IsClosedEntries l₂ := by
  rcases h with ⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, h₁, h₂⟩ | ⟨a, φ, h₁, h₂⟩
  · exact Or.inl ⟨i, a, φ, h₁.mono hsub, h₂.mono hsub⟩
  · exact Or.inr (Or.inl ⟨i, φ, h₁.mono hsub, h₂.mono hsub⟩)
  · exact Or.inr (Or.inr ⟨a, φ, h₁.mono hsub, h₂.mono hsub⟩)

end CalculiAndNodes

section Rules

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Single-step tableau expansion relation `Step c nd children` in calculus `c`: applying a
tableau rule to node `nd` produces the nonempty list `children` of length `1` or `2`. -/
inductive Step : HybridCalculus → TableauNode P N₁ N₂ → List (TableauNode P N₁ N₂) → Prop
  /-- Rule $[\neg\neg]$: from `@_i @_a ¬¬φ` derive `@_i @_a φ`. -/
  | negNeg (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.neg (.neg φ))), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.at2 a φ), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 a φ), false⟩]]
  /-- Rule $[\land]$: from `@_i @_a (φ ∧ ψ)` derive `@_i @_a φ` and `@_i @_a ψ`. -/
  | and (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a : N₂)
      (φ ψ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.and φ ψ)), acc⟩ ∈ nd.entries)
      (hnew : ∃ e ∈ ([⟨.at1 i (.at2 a φ), false⟩, ⟨.at1 i (.at2 a ψ), false⟩] :
          List (TabEntry P N₁ N₂)), e ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 a φ), false⟩, ⟨.at1 i (.at2 a ψ), false⟩]]
  /-- Rule $[\neg\land]$: branch `@_i @_a ¬(φ ∧ ψ)` into `@_i @_a ¬φ` and `@_i @_a ¬ψ`. -/
  | negAnd (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a : N₂)
      (φ ψ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.neg (.and φ ψ))), acc⟩ ∈ nd.entries)
      (hnew₁ : ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∉ nd.entries)
      (hnew₂ : ⟨.at1 i (.at2 a (.neg ψ)), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 a (.neg φ)), false⟩],
        appendNew nd [⟨.at1 i (.at2 a (.neg ψ)), false⟩]]
  /-- Rule $[\diamondsuit_1]$: expand `@_i @_a ◇₁φ` with fresh `j` into `@_i ◇₁j` (acc.) and
  `@_j @_a φ`. -/
  | dia1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (hmem : ⟨.at1 i (.at2 a (.dia1 φ)), false⟩ ∈ nd.entries)
      (hunexp : .at1 i (.at2 a (.dia1 φ)) ∉ nd.expandedDia1)
      (hfresh : j ∉ branchNoms1 nd.entries) :
      Step c nd [⟨nd.entries ++ [⟨.at1 i (.dia1 (.nom1 j)), true⟩, ⟨.at1 j (.at2 a φ), false⟩],
        .at1 i (.at2 a (.dia1 φ)) :: nd.expandedDia1, nd.expandedDia2⟩]
  /-- Rule $[\diamondsuit_2]$ (HPL only): expand `@_i @_a ◇₂φ` with fresh `b` into `@_a ◇₂b` and
  `@_i @_b φ`. -/
  | dia2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (hc : c = .hpl)
      (hmem : ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ nd.entries)
      (hunexp : .at1 i (.at2 a (.dia2 φ)) ∉ nd.expandedDia2)
      (hfresh : b ∉ branchNoms2 nd.entries) :
      Step c nd [⟨nd.entries ++ [⟨.at2 a (.dia2 (.nom2 b)), false⟩, ⟨.at1 i (.at2 b φ), false⟩],
        nd.expandedDia1, .at1 i (.at2 a (.dia2 φ)) :: nd.expandedDia2⟩]
  /-- Rule $[\diamondsuit_2^d]$ (non-HPL): expand non-accessibility `@_i @_a ◇₂φ` with fresh `b`
  into `@_i @_a ◇₂b` (acc.) and `@_i @_b φ`. -/
  | dia2d (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (hc : c ≠ .hpl)
      (hmem : ⟨.at1 i (.at2 a (.dia2 φ)), false⟩ ∈ nd.entries)
      (hunexp : .at1 i (.at2 a (.dia2 φ)) ∉ nd.expandedDia2)
      (hfresh : b ∉ branchNoms2 nd.entries) :
      Step c nd [⟨nd.entries ++
          [⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩, ⟨.at1 i (.at2 b φ), false⟩],
        nd.expandedDia1, .at1 i (.at2 a (.dia2 φ)) :: nd.expandedDia2⟩]
  /-- Rule $[\neg\diamondsuit_1]$: from `@_i @_a ¬◇₁φ` and `@_i ◇₁j` derive `@_j @_a ¬φ`. -/
  | negDia1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (hmem₁ : ⟨.at1 i (.at2 a (.neg (.dia1 φ))), acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at1 i (.dia1 (.nom1 j)), acc₂⟩ ∈ nd.entries)
      (hnew : ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 j (.at2 a (.neg φ)), false⟩]]
  /-- Rule $[\neg\diamondsuit_2]$ (HPL only): from `@_i @_a ¬◇₂φ` and `@_a ◇₂b` derive
  `@_i @_b ¬φ`. -/
  | negDia2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool) (hc : c = .hpl)
      (hmem₁ : ⟨.at1 i (.at2 a (.neg (.dia2 φ))), acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at2 a (.dia2 (.nom2 b)), acc₂⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 b (.neg φ)), false⟩]]
  /-- Rule $[\neg\diamondsuit_2^d]$ (non-HPL): from `@_i @_a ¬◇₂φ` and `@_i @_a ◇₂b` derive
  `@_i @_b ¬φ`. -/
  | negDia2d (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool) (hc : c ≠ .hpl)
      (hmem₁ : ⟨.at1 i (.at2 a (.neg (.dia2 φ))), acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), acc₂⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 b (.neg φ)), false⟩]]
  /-- Rule $[@_1]$: from `@_i @_a @_j φ` derive `@_j @_a φ`. -/
  | at1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.at1 j φ)), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 j (.at2 a φ), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 j (.at2 a φ), false⟩]]
  /-- Rule $[@_2]$: from `@_i @_a @_b φ` derive `@_i @_b φ`. -/
  | at2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.at2 b φ)), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.at2 b φ), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 b φ), false⟩]]
  /-- Rule $[\neg@_1]$: from `@_i @_a ¬@_j φ` derive `@_j @_a ¬φ`. -/
  | negAt1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.neg (.at1 j φ))), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 j (.at2 a (.neg φ)), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 j (.at2 a (.neg φ)), false⟩]]
  /-- Rule $[\neg@_2]$: from `@_i @_a ¬@_b φ` derive `@_i @_b ¬φ`. -/
  | negAt2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (acc : Bool)
      (hmem : ⟨.at1 i (.at2 a (.neg (.at2 b φ))), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.at2 b (.neg φ)), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 b (.neg φ)), false⟩]]
  /-- Rule $[Red_1]$: from `@_i @_a s` with `IsNom1Lit s` derive `@_i s`. -/
  | red1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a : N₂)
      (s : HplFormula P N₁ N₂) (acc : Bool) (hs : IsNom1Lit s)
      (hmem : ⟨.at1 i (.at2 a s), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i s, false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i s, false⟩]]
  /-- Rule $[Red_2]$: from `@_i @_a t` with `IsNom2Lit t` derive `@_a t`. -/
  | red2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a : N₂)
      (t : HplFormula P N₁ N₂) (acc : Bool) (ht : IsNom2Lit t)
      (hmem : ⟨.at1 i (.at2 a t), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at2 a t, false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at2 a t, false⟩]]
  /-- Rule $[\neg_1]$: from `@_i ¬j` derive `@_j j`. -/
  | neg1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (acc : Bool)
      (hmem : ⟨.at1 i (.neg (.nom1 j)), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 j (.nom1 j), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 j (.nom1 j), false⟩]]
  /-- Rule $[\neg_2]$: from `@_a ¬b` derive `@_b b`. -/
  | neg2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (a b : N₂) (acc : Bool)
      (hmem : ⟨.at2 a (.neg (.nom2 b)), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at2 b (.nom2 b), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at2 b (.nom2 b), false⟩]]
  /-- Rule $[Id_1]$: from `@_i @_a φ` and `@_i j` derive `@_j @_a φ` (non-acc. if `c ≠ .hpl`). -/
  | id1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (a : N₂)
      (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (hmem₁ : ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at1 i (.nom1 j), acc₂⟩ ∈ nd.entries)
      (hacc : c = .hpl ∨ (acc₁ = false ∧ acc₂ = false))
      (hnew : ⟨.at1 j (.at2 a φ), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 j (.at2 a φ), false⟩]]
  /-- Rule $[Id_2]$: from `@_i @_a φ` and `@_a b` derive `@_i @_b φ` (non-acc. if `c ≠ .hpl`). -/
  | id2 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i : N₁) (a b : N₂)
      (φ : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool)
      (hmem₁ : ⟨.at1 i (.at2 a φ), acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at2 a (.nom2 b), acc₂⟩ ∈ nd.entries)
      (hacc : c = .hpl ∨ (acc₁ = false ∧ acc₂ = false))
      (hnew : ⟨.at1 i (.at2 b φ), false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 b φ), false⟩]]
  /-- Rule $[Id'_1]$: from `@_i s` with `IsNom1Lit s` and `@_i j` derive `@_j s`. -/
  | id1' (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁)
      (s : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool) (hs : IsNom1Lit s)
      (hmem₁ : ⟨.at1 i s, acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at1 i (.nom1 j), acc₂⟩ ∈ nd.entries)
      (hnew : ⟨.at1 j s, false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 j s, false⟩]]
  /-- Rule $[Id'_2]$: from `@_a t` with `IsNom2Lit t` and `@_a b` derive `@_b t`. -/
  | id2' (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (a b : N₂)
      (t : HplFormula P N₁ N₂) (acc₁ acc₂ : Bool) (ht : IsNom2Lit t)
      (hmem₁ : ⟨.at2 a t, acc₁⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at2 a (.nom2 b), acc₂⟩ ∈ nd.entries)
      (hnew : ⟨.at2 b t, false⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at2 b t, false⟩]]
  /-- Rule $[Dec]$ ($\mathbf{TAB}+Dec$, $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$): from acc.
  entries `@_i ◇₁j` and `@_j @_a ◇₂b` derive acc. entry `@_i @_a ◇₂b`. -/
  | dec (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j : N₁) (a b : N₂)
      (hc : c = .tabDec ∨ c = .tabDecBridge)
      (hmem₁ : ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at1 j (.at2 a (.dia2 (.nom2 b))), true⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩]]
  /-- Rule $[\mathrm{Bridge}_1]$ ($\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$): from acc. entry
  `@_i ◇₁j` and `@_j k` derive acc. entry `@_i ◇₁k`. -/
  | bridge1 (c : HybridCalculus) (nd : TableauNode P N₁ N₂) (i j k : N₁) (acc : Bool)
      (hc : c = .tabDecBridge)
      (hmem₁ : ⟨.at1 i (.dia1 (.nom1 j)), true⟩ ∈ nd.entries)
      (hmem₂ : ⟨.at1 j (.nom1 k), acc⟩ ∈ nd.entries)
      (hnew : ⟨.at1 i (.dia1 (.nom1 k)), true⟩ ∉ nd.entries) :
      Step c nd [appendNew nd [⟨.at1 i (.dia1 (.nom1 k)), true⟩]]

/-- Convenience constructor for `Step.and` when either conjunct is not yet in `nd.entries`. -/
theorem Step.and_of_notMem {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {i : N₁} {a : N₂} {φ ψ : HplFormula P N₁ N₂} {acc : Bool}
    (hmem : ⟨.at1 i (.at2 a (.and φ ψ)), acc⟩ ∈ nd.entries)
    (hnew : ⟨.at1 i (.at2 a φ), false⟩ ∉ nd.entries ∨
      ⟨.at1 i (.at2 a ψ), false⟩ ∉ nd.entries) :
    Step c nd [appendNew nd [⟨.at1 i (.at2 a φ), false⟩, ⟨.at1 i (.at2 a ψ), false⟩]] := by
  refine Step.and c nd i a φ ψ acc hmem ?_
  rcases hnew with h₁ | h₂
  · exact ⟨⟨.at1 i (.at2 a φ), false⟩, List.mem_cons_self, h₁⟩
  · exact ⟨⟨.at1 i (.at2 a ψ), false⟩, List.mem_cons_of_mem _ List.mem_cons_self, h₂⟩

/-- Every entry of `nd` persists in every child node produced by `Step`. -/
theorem Step.entries_subset {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children)
    {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ children) : ∀ e ∈ nd.entries, e ∈ nd'.entries := by
  cases hstep <;> · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl <;> exact fun _ he ↦ List.mem_append_left _ he

/-- Every formula in `nd.expandedDia1` persists in every child node produced by `Step`. -/
theorem Step.expandedDia1_subset {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children)
    {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ children) :
    ∀ f ∈ nd.expandedDia1, f ∈ nd'.expandedDia1 := by
  cases hstep <;> · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl <;>
                      exact fun f hf ↦ by first | exact List.mem_cons_of_mem _ hf | exact hf

/-- Every formula in `nd.expandedDia2` persists in every child node produced by `Step`. -/
theorem Step.expandedDia2_subset {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children)
    {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ children) :
    ∀ f ∈ nd.expandedDia2, f ∈ nd'.expandedDia2 := by
  cases hstep <;> · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl <;>
                      exact fun f hf ↦ by first | exact List.mem_cons_of_mem _ hf | exact hf

/-- Every `Step` produces a nonempty list of child nodes. -/
theorem Step.children_ne_nil {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children) : children ≠ [] := by
  cases hstep <;> exact List.cons_ne_nil _ _

/-- Every `Step` produces at most two child nodes. -/
theorem Step.children_length_le_two {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children) :
    children.length ≤ 2 := by cases hstep <;> simp

/-- Every `Step` produces either one or two child nodes. -/
theorem Step.children_length_eq_one_or_two {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children) :
    children.length = 1 ∨ children.length = 2 := by cases hstep <;> simp

private lemma Step.mono_non_hpl {c₁ c₂ : HybridCalculus} (hc₁ : c₁ ≠ .hpl) (hc₂ : c₂ ≠ .hpl)
    (hdec : c₁ = .tabDec ∨ c₁ = .tabDecBridge → c₂ = .tabDec ∨ c₂ = .tabDecBridge)
    (hbr : c₁ = .tabDecBridge → c₂ = .tabDecBridge)
    {nd : TableauNode P N₁ N₂} {children : List (TableauNode P N₁ N₂)}
    (hstep : Step c₁ nd children) : Step c₂ nd children := by
  cases hstep with
  | negNeg i a φ acc h₁ h₂ => exact .negNeg c₂ nd i a φ acc h₁ h₂
  | and i a φ ψ acc h₁ h₂ => exact .and c₂ nd i a φ ψ acc h₁ h₂
  | negAnd i a φ ψ acc h₁ h₂ h₃ => exact .negAnd c₂ nd i a φ ψ acc h₁ h₂ h₃
  | dia1 i j a φ h₁ h₂ h₃ => exact .dia1 c₂ nd i j a φ h₁ h₂ h₃
  | dia2 _ _ _ _ hc _ _ _ => exact False.elim (hc₁ hc)
  | dia2d i a b φ _ h₁ h₂ h₃ => exact .dia2d c₂ nd i a b φ hc₂ h₁ h₂ h₃
  | negDia1 i j a φ acc₁ acc₂ h₁ h₂ h₃ => exact .negDia1 c₂ nd i j a φ acc₁ acc₂ h₁ h₂ h₃
  | negDia2 _ _ _ _ _ _ hc _ _ _ => exact False.elim (hc₁ hc)
  | negDia2d i a b φ acc₁ acc₂ _ h₁ h₂ h₃ =>
    exact .negDia2d c₂ nd i a b φ acc₁ acc₂ hc₂ h₁ h₂ h₃
  | at1 i j a φ acc h₁ h₂ => exact .at1 c₂ nd i j a φ acc h₁ h₂
  | at2 i a b φ acc h₁ h₂ => exact .at2 c₂ nd i a b φ acc h₁ h₂
  | negAt1 i j a φ acc h₁ h₂ => exact .negAt1 c₂ nd i j a φ acc h₁ h₂
  | negAt2 i a b φ acc h₁ h₂ => exact .negAt2 c₂ nd i a b φ acc h₁ h₂
  | red1 i a s acc hs h₁ h₂ => exact .red1 c₂ nd i a s acc hs h₁ h₂
  | red2 i a t acc ht h₁ h₂ => exact .red2 c₂ nd i a t acc ht h₁ h₂
  | neg1 i j acc h₁ h₂ => exact .neg1 c₂ nd i j acc h₁ h₂
  | neg2 a b acc h₁ h₂ => exact .neg2 c₂ nd a b acc h₁ h₂
  | id1 i j a φ acc₁ acc₂ h₁ h₂ hacc h₃ =>
    exact .id1 c₂ nd i j a φ acc₁ acc₂ h₁ h₂ (hacc.elim (fun h ↦ False.elim (hc₁ h)) Or.inr) h₃
  | id2 i a b φ acc₁ acc₂ h₁ h₂ hacc h₃ =>
    exact .id2 c₂ nd i a b φ acc₁ acc₂ h₁ h₂ (hacc.elim (fun h ↦ False.elim (hc₁ h)) Or.inr) h₃
  | id1' i j s acc₁ acc₂ hs h₁ h₂ h₃ => exact .id1' c₂ nd i j s acc₁ acc₂ hs h₁ h₂ h₃
  | id2' a b t acc₁ acc₂ ht h₁ h₂ h₃ => exact .id2' c₂ nd a b t acc₁ acc₂ ht h₁ h₂ h₃
  | dec i j a b hc h₁ h₂ h₃ => exact .dec c₂ nd i j a b (hdec hc) h₁ h₂ h₃
  | bridge1 i j k acc hc h₁ h₂ h₃ => exact .bridge1 c₂ nd i j k acc (hbr hc) h₁ h₂ h₃

/-- Every $\mathbf{HdPL}$ step is also a valid $\mathbf{TAB}+Dec$ step. -/
theorem Step.tabDec_of_hdpl {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step .hdpl nd children) :
    Step .tabDec nd children :=
  hstep.mono_non_hpl (by decide) (by decide) (by rintro (h | h) <;> cases h) (by intro h; cases h)

/-- Every $\mathbf{TAB}+Dec$ step is also a valid $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ step. -/
theorem Step.tabDecBridge_of_tabDec {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step .tabDec nd children) :
    Step .tabDecBridge nd children :=
  hstep.mono_non_hpl (by decide) (by decide) (fun _ ↦ Or.inr rfl) (by intro h; cases h)

/-- Every $\mathbf{HdPL}$ step is also a valid $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ step. -/
theorem Step.tabDecBridge_of_hdpl {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step .hdpl nd children) :
    Step .tabDecBridge nd children :=
  hstep.tabDec_of_hdpl.tabDecBridge_of_tabDec

/-- An HPL step that uses neither second-dimension modal rules nor accessibility-tagged `Id`
premises is valid in any calculus `c`. -/
theorem Step.hdpl_of_hpl_non_modal2 (c : HybridCalculus)
    {nd : TableauNode P N₁ N₂} {children : List (TableauNode P N₁ N₂)}
    (hstep : Step .hpl nd children)
    (hnoDia2 : ∀ i a φ acc, ⟨.at1 i (.at2 a (.dia2 φ)), acc⟩ ∉ nd.entries)
    (hnoNegDia2 : ∀ i a φ acc, ⟨.at1 i (.at2 a (.neg (.dia2 φ))), acc⟩ ∉ nd.entries)
    (hnoAcc : ∀ e ∈ nd.entries, e.isAcc = false) :
    Step c nd children := by
  cases hstep with
  | negNeg i a φ acc h₁ h₂ => exact .negNeg c nd i a φ acc h₁ h₂
  | and i a φ ψ acc h₁ h₂ => exact .and c nd i a φ ψ acc h₁ h₂
  | negAnd i a φ ψ acc h₁ h₂ h₃ => exact .negAnd c nd i a φ ψ acc h₁ h₂ h₃
  | dia1 i j a φ h₁ h₂ h₃ => exact .dia1 c nd i j a φ h₁ h₂ h₃
  | dia2 i a _ φ _ hmem _ _ => exact False.elim (hnoDia2 i a φ false hmem)
  | dia2d _ _ _ _ hne _ _ _ => exact False.elim (hne rfl)
  | negDia1 i j a φ acc₁ acc₂ h₁ h₂ h₃ => exact .negDia1 c nd i j a φ acc₁ acc₂ h₁ h₂ h₃
  | negDia2 i a _ φ acc₁ _ _ hmem₁ _ _ => exact False.elim (hnoNegDia2 i a φ acc₁ hmem₁)
  | negDia2d _ _ _ _ _ _ hne _ _ _ => exact False.elim (hne rfl)
  | at1 i j a φ acc h₁ h₂ => exact .at1 c nd i j a φ acc h₁ h₂
  | at2 i a b φ acc h₁ h₂ => exact .at2 c nd i a b φ acc h₁ h₂
  | negAt1 i j a φ acc h₁ h₂ => exact .negAt1 c nd i j a φ acc h₁ h₂
  | negAt2 i a b φ acc h₁ h₂ => exact .negAt2 c nd i a b φ acc h₁ h₂
  | red1 i a s acc hs h₁ h₂ => exact .red1 c nd i a s acc hs h₁ h₂
  | red2 i a t acc ht h₁ h₂ => exact .red2 c nd i a t acc ht h₁ h₂
  | neg1 i j acc h₁ h₂ => exact .neg1 c nd i j acc h₁ h₂
  | neg2 a b acc h₁ h₂ => exact .neg2 c nd a b acc h₁ h₂
  | id1 i j a φ acc₁ acc₂ h₁ h₂ _ h₃ =>
    exact .id1 c nd i j a φ acc₁ acc₂ h₁ h₂ (Or.inr ⟨hnoAcc _ h₁, hnoAcc _ h₂⟩) h₃
  | id2 i a b φ acc₁ acc₂ h₁ h₂ _ h₃ =>
    exact .id2 c nd i a b φ acc₁ acc₂ h₁ h₂ (Or.inr ⟨hnoAcc _ h₁, hnoAcc _ h₂⟩) h₃
  | id1' i j s acc₁ acc₂ hs h₁ h₂ h₃ => exact .id1' c nd i j s acc₁ acc₂ hs h₁ h₂ h₃
  | id2' a b t acc₁ acc₂ ht h₁ h₂ h₃ => exact .id2' c nd a b t acc₁ acc₂ ht h₁ h₂ h₃
  | dec _ _ _ _ hc' _ _ _ => rcases hc' with h | h <;> cases h
  | bridge1 _ _ _ _ hc' _ _ _ => cases hc'

end Rules

section DerivationTableaux

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Rooted prefix derivation tree predicate `IsDerivationTableau c r T` for calculus `c` and
root formula `r`: `T []` holds only `⟨r, false⟩`, `none` propagates to extensions, and every
non-leaf node `nd` is open and expands by `Step c nd` to one (`[false]`) or two
(`[false], [true]`) children. -/
def IsDerivationTableau (c : HybridCalculus) (r : HplFormula P N₁ N₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) : Prop :=
  T [] = some ⟨[⟨r, false⟩], [], []⟩ ∧
    (∀ p b, T p = none → T (p ++ [b]) = none) ∧
    (∀ p nd, T p = some nd →
      (T (p ++ [false]) = none ∧ T (p ++ [true]) = none) ∨
      (¬ IsClosedEntries nd.entries ∧
        ((∃ nd₁, Step c nd [nd₁] ∧ T (p ++ [false]) = some nd₁ ∧ T (p ++ [true]) = none) ∨
         (∃ ndL ndR, Step c nd [ndL, ndR] ∧
           T (p ++ [false]) = some ndL ∧ T (p ++ [true]) = some ndR))))

/-- Definitional expansion of `IsDerivationTableau`. -/
lemma isDerivationTableau_def (c : HybridCalculus) (r : HplFormula P N₁ N₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) :
    IsDerivationTableau c r T = (T [] = some ⟨[⟨r, false⟩], [], []⟩ ∧
      (∀ p b, T p = none → T (p ++ [b]) = none) ∧
      (∀ p nd, T p = some nd → (T (p ++ [false]) = none ∧ T (p ++ [true]) = none) ∨
        (¬ IsClosedEntries nd.entries ∧
          ((∃ nd₁, Step c nd [nd₁] ∧ T (p ++ [false]) = some nd₁ ∧ T (p ++ [true]) = none) ∨
           (∃ ndL ndR, Step c nd [ndL, ndR] ∧
             T (p ++ [false]) = some ndL ∧ T (p ++ [true]) = some ndR))))) := rfl

/-- Maximality predicate for a derivation tableau: every open leaf admits no further `Step`. -/
def IsMaximalTableau (c : HybridCalculus) (r : HplFormula P N₁ N₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) : Prop :=
  IsDerivationTableau c r T ∧
    ∀ p nd, T p = some nd → T (p ++ [false]) = none → T (p ++ [true]) = none →
      ¬ IsClosedEntries nd.entries → ¬ ∃ children, Step c nd children

/-- Definitional expansion of `IsMaximalTableau`. -/
lemma isMaximalTableau_def (c : HybridCalculus) (r : HplFormula P N₁ N₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) :
    IsMaximalTableau c r T = (IsDerivationTableau c r T ∧
      ∀ p nd, T p = some nd → T (p ++ [false]) = none → T (p ++ [true]) = none →
        ¬ IsClosedEntries nd.entries → ¬ ∃ children, Step c nd children) := rfl

/-- A branch path in a binary tableau tree: either a finite path `p` or an infinite Boolean
sequence `f : ℕ → Bool`. -/
inductive BranchPath : Type
  /-- A finite path in the tree. -/
  | finite (p : List Bool) : BranchPath
  /-- An infinite ray in the tree. -/
  | infinite (f : ℕ → Bool) : BranchPath

/-- Length-`n` finite prefix list of an infinite Boolean sequence `f : ℕ → Bool`. -/
def prefixList (f : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => prefixList f n ++ [f n]

/-- Definitional expansion of `prefixList`. -/
lemma prefixList_def (f : ℕ → Bool) (n : ℕ) :
    prefixList f n = match n with | 0 => [] | k + 1 => prefixList f k ++ [f k] := by
  cases n <;> rfl

/-- Zero-length prefix of an infinite path is `[]`. -/
@[simp, grind =] theorem prefixList_zero (f : ℕ → Bool) : prefixList f 0 = [] := rfl

/-- Successor prefix of an infinite path appends `f n`. -/
@[simp, grind =] theorem prefixList_succ (f : ℕ → Bool) (n : ℕ) :
    prefixList f (n + 1) = prefixList f n ++ [f n] := rfl

/-- The length of `prefixList f n` is `n`. -/
@[simp, grind =] theorem prefixList_length (f : ℕ → Bool) (n : ℕ) :
    (prefixList f n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- Prefix monotonicity along `prefixList f`: if `m ≤ n`, then
`prefixList f m <+: prefixList f n`. -/
theorem prefixList_isPrefix_of_le (f : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    prefixList f m <+: prefixList f n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans ⟨[f _], rfl⟩

/-- Predicate asserting that `b` is a valid path inside the domain of tableau `T`. -/
def IsBranch (T : List Bool → Option (TableauNode P N₁ N₂)) : BranchPath → Prop
  | .finite p => (T p).isSome
  | .infinite f => ∀ n, (T (prefixList f n)).isSome

/-- Definitional expansion of `IsBranch`. -/
lemma isBranch_def (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    IsBranch T b = match b with
      | .finite p => (T p).isSome
      | .infinite f => ∀ n, (T (prefixList f n)).isSome := by cases b <;> rfl

/-- Finite branch characterization for `IsBranch`. -/
@[simp] theorem isBranch_finite (T : List Bool → Option (TableauNode P N₁ N₂)) (p : List Bool) :
    IsBranch T (.finite p) ↔ (T p).isSome := Iff.rfl

/-- Infinite branch characterization for `IsBranch`. -/
@[simp] theorem isBranch_infinite (T : List Bool → Option (TableauNode P N₁ N₂)) (f : ℕ → Bool) :
    IsBranch T (.infinite f) ↔ ∀ n, (T (prefixList f n)).isSome := Iff.rfl

/-- Predicate asserting that `b` is a maximal branch of `T`: either a finite leaf with both
child slots `none`, or an infinite path inside `T`. -/
def IsMaximalBranch (T : List Bool → Option (TableauNode P N₁ N₂)) : BranchPath → Prop
  | .finite p => (T p).isSome ∧ T (p ++ [false]) = none ∧ T (p ++ [true]) = none
  | .infinite f => ∀ n, (T (prefixList f n)).isSome

/-- Definitional expansion of `IsMaximalBranch`. -/
lemma isMaximalBranch_def (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    IsMaximalBranch T b = match b with
      | .finite p => (T p).isSome ∧ T (p ++ [false]) = none ∧ T (p ++ [true]) = none
      | .infinite f => ∀ n, (T (prefixList f n)).isSome := by cases b <;> rfl

/-- Finite maximal branch characterization for `IsMaximalBranch`. -/
@[simp]
theorem isMaximalBranch_finite (T : List Bool → Option (TableauNode P N₁ N₂)) (p : List Bool) :
    IsMaximalBranch T (.finite p) ↔
      (T p).isSome ∧ T (p ++ [false]) = none ∧ T (p ++ [true]) = none := Iff.rfl

/-- Infinite maximal branch characterization for `IsMaximalBranch`. -/
@[simp]
theorem isMaximalBranch_infinite (T : List Bool → Option (TableauNode P N₁ N₂)) (f : ℕ → Bool) :
    IsMaximalBranch T (.infinite f) ↔ ∀ n, (T (prefixList f n)).isSome := Iff.rfl

/-- Every maximal branch of `T` is a branch of `T`. -/
theorem IsMaximalBranch.isBranch {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath}
    (hb : IsMaximalBranch T b) : IsBranch T b := by
  cases b with | finite _ => exact hb.1 | infinite _ => exact hb

/-- Set of tableau entries appearing at nodes along branch path `b` in `T`. -/
def BranchSet (T : List Bool → Option (TableauNode P N₁ N₂)) :
    BranchPath → Set (TabEntry P N₁ N₂)
  | .finite p => { e | ∃ q, q <+: p ∧ ∃ nd, T q = some nd ∧ e ∈ nd.entries }
  | .infinite f => { e | ∃ n, ∃ nd, T (prefixList f n) = some nd ∧ e ∈ nd.entries }

/-- Definitional expansion of `BranchSet`. -/
lemma branchSet_def (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    BranchSet T b = match b with
      | .finite p => { e | ∃ q, q <+: p ∧ ∃ nd, T q = some nd ∧ e ∈ nd.entries }
      | .infinite f => { e | ∃ n, ∃ nd, T (prefixList f n) = some nd ∧ e ∈ nd.entries } := by
  cases b <;> rfl

/-- Membership in `BranchSet` along a finite branch. -/
@[simp]
theorem mem_branchSet_finite (T : List Bool → Option (TableauNode P N₁ N₂)) (p : List Bool)
    (e : TabEntry P N₁ N₂) :
    e ∈ BranchSet T (.finite p) ↔ ∃ q, q <+: p ∧ ∃ nd, T q = some nd ∧ e ∈ nd.entries := Iff.rfl

/-- Membership in `BranchSet` along an infinite branch. -/
@[simp]
theorem mem_branchSet_infinite (T : List Bool → Option (TableauNode P N₁ N₂)) (f : ℕ → Bool)
    (e : TabEntry P N₁ N₂) :
    e ∈ BranchSet T (.infinite f) ↔
      ∃ n, ∃ nd, T (prefixList f n) = some nd ∧ e ∈ nd.entries := Iff.rfl

/-- Set of formulas occurring (with either accessibility flag) along branch `b` of `T`. -/
def BranchFormulas (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    Set (HplFormula P N₁ N₂) := TabEntry.formula '' BranchSet T b

/-- Definitional expansion of `BranchFormulas`. -/
lemma branchFormulas_def (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    BranchFormulas T b = TabEntry.formula '' BranchSet T b := rfl

/-- Membership characterization for `BranchFormulas`. -/
theorem mem_branchFormulas_iff (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath)
    (φ : HplFormula P N₁ N₂) :
    φ ∈ BranchFormulas T b ↔ ∃ acc, ⟨φ, acc⟩ ∈ BranchSet T b :=
  ⟨fun ⟨⟨_, acc⟩, h, rfl⟩ ↦ ⟨acc, h⟩, fun ⟨acc, h⟩ ↦ ⟨⟨φ, acc⟩, h, rfl⟩⟩

/-- `none` propagates along arbitrary list extensions in any derivation tableau. -/
theorem IsDerivationTableau.none_append_list {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {q : List Bool} (hq : T q = none) (suf : List Bool) : T (q ++ suf) = none := by
  induction suf generalizing q with
  | nil => simpa using hq
  | cons b tl ih => rw [show q ++ b :: tl = (q ++ [b]) ++ tl by simp]; exact ih (hT.2.1 q b hq)

/-- Every prefix of an active node in a derivation tableau is active. -/
theorem IsDerivationTableau.isSome_of_prefix {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {q p : List Bool} (hpre : q <+: p) (hp : (T p).isSome) : (T q).isSome := by
  rcases hpre with ⟨suf, rfl⟩
  cases hq : T q with | some _ => rfl | none => rw [hT.none_append_list hq suf] at hp; simp at hp

private lemma IsDerivationTableau.step_children {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {b : Bool} {nd nd' : TableauNode P N₁ N₂}
    (hp : T p = some nd) (hpb : T (p ++ [b]) = some nd') :
    ∃ children, Step c nd children ∧ nd' ∈ children := by
  rcases hT.2.2 p nd hp with ⟨hnoneF, hnoneT⟩ | ⟨_, hstep⟩
  · cases b <;> [rw [hnoneF] at hpb; rw [hnoneT] at hpb] <;> cases hpb
  · rcases hstep with ⟨_, hs₁, hF, hT'⟩ | ⟨_, _, hs₂, hF, hT'⟩
    · cases b
      · rw [hF] at hpb; cases hpb; exact ⟨_, hs₁, List.mem_cons_self⟩
      · rw [hT'] at hpb; cases hpb
    · cases b
      · rw [hF] at hpb; cases hpb; exact ⟨_, hs₂, List.mem_cons_self⟩
      · rw [hT'] at hpb; cases hpb; exact ⟨_, hs₂, List.mem_cons_of_mem _ List.mem_cons_self⟩

private lemma IsDerivationTableau.prefix_rel {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (R : TableauNode P N₁ N₂ → TableauNode P N₁ N₂ → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hstep : ∀ {nd ch nd'}, Step c nd ch → nd' ∈ ch → R nd nd')
    {q p : List Bool} (hpre : q <+: p) {nd₀ nd : TableauNode P N₁ N₂}
    (hq : T q = some nd₀) (hp : T p = some nd) : R nd₀ nd := by
  rcases hpre with ⟨suf, rfl⟩
  induction suf using List.reverseRecOn generalizing nd with
  | nil => rw [List.append_nil] at hp; rw [hq] at hp; cases hp; exact hrefl _
  | append_singleton suf' b ih =>
    rw [← List.append_assoc] at hp
    obtain ⟨nd', hq'⟩ := Option.isSome_iff_exists.mp
      (hT.isSome_of_prefix ⟨[b], rfl⟩ (by rw [hp]; rfl))
    obtain ⟨ch, hs, hm⟩ := hT.step_children hq' hp
    exact htrans (ih hq') (hstep hs hm)

/-- Prefix monotonicity of node entries along any prefix `q <+: p` in a derivation tableau. -/
theorem entries_mono_prefix {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {q p : List Bool} (hpre : q <+: p) {nd₀ nd : TableauNode P N₁ N₂}
    (hq : T q = some nd₀) (hp : T p = some nd) : ∀ e ∈ nd₀.entries, e ∈ nd.entries :=
  hT.prefix_rel (fun a b ↦ ∀ e ∈ a.entries, e ∈ b.entries) (fun _ _ h ↦ h)
    (fun h₁ h₂ e he ↦ h₂ e (h₁ e he)) (fun hs hm ↦ hs.entries_subset hm) hpre hq hp

/-- Prefix monotonicity of `expandedDia1` along any prefix `q <+: p` in a derivation tableau. -/
theorem expandedDia1_mono_prefix {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {q p : List Bool} (hpre : q <+: p) {nd₀ nd : TableauNode P N₁ N₂}
    (hq : T q = some nd₀) (hp : T p = some nd) : ∀ f ∈ nd₀.expandedDia1, f ∈ nd.expandedDia1 :=
  hT.prefix_rel (fun a b ↦ ∀ f ∈ a.expandedDia1, f ∈ b.expandedDia1) (fun _ _ h ↦ h)
    (fun h₁ h₂ f hf ↦ h₂ f (h₁ f hf)) (fun hs hm ↦ hs.expandedDia1_subset hm) hpre hq hp

/-- Prefix monotonicity of `expandedDia2` along any prefix `q <+: p` in a derivation tableau. -/
theorem expandedDia2_mono_prefix {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {q p : List Bool} (hpre : q <+: p) {nd₀ nd : TableauNode P N₁ N₂}
    (hq : T q = some nd₀) (hp : T p = some nd) : ∀ f ∈ nd₀.expandedDia2, f ∈ nd.expandedDia2 :=
  hT.prefix_rel (fun a b ↦ ∀ f ∈ a.expandedDia2, f ∈ b.expandedDia2) (fun _ _ h ↦ h)
    (fun h₁ h₂ f hf ↦ h₂ f (h₁ f hf)) (fun hs hm ↦ hs.expandedDia2_subset hm) hpre hq hp

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, `BranchSet` coincides
with `{ e | e ∈ nd.entries }`. -/
theorem branchSet_finite_eq {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) :
    BranchSet T (.finite p) = { e | e ∈ nd.entries } :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hpre, _, hq, he⟩ ↦ entries_mono_prefix hT hpre hq hp _ he,
    fun he ↦ ⟨p, List.prefix_refl p, nd, hp, he⟩⟩

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, `BranchFormulas`
coincides with `TabEntry.hasFormula nd.entries`. -/
theorem branchFormulas_finite_iff {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) {φ : HplFormula P N₁ N₂} :
    φ ∈ BranchFormulas T (.finite p) ↔ TabEntry.hasFormula nd.entries φ := by
  rw [mem_branchFormulas_iff, branchSet_finite_eq hT hp, TabEntry.hasFormula_iff]; rfl

/-- Every entry on an infinite branch of a derivation tableau persists at all sufficiently long
finite prefixes. -/
theorem mem_branchSet_prefix_of_infinite {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {f : ℕ → Bool} (hf : IsBranch T (.infinite f)) {e : TabEntry P N₁ N₂}
    (he : e ∈ BranchSet T (.infinite f)) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∃ nd, T (prefixList f n) = some nd ∧ e ∈ nd.entries := by
  rcases he with ⟨m, ndm, hm, hem⟩
  refine ⟨m, fun n hmn ↦ ?_⟩
  obtain ⟨ndn, hn⟩ := Option.isSome_iff_exists.mp (hf n)
  exact ⟨ndn, hn, entries_mono_prefix hT (prefixList_isPrefix_of_le f hmn) hm hn e hem⟩

/-- Closure predicate for a tableau branch: the branch formulas contain `@_i @_a φ` and
`@_i @_a ¬φ`, `@_i φ` and `@_i ¬φ`, or `@_a φ` and `@_a ¬φ`. -/
def IsClosedBranch (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) : Prop :=
  (∃ i a φ,
      .at1 i (.at2 a φ) ∈ BranchFormulas T b ∧ .at1 i (.at2 a (.neg φ)) ∈ BranchFormulas T b) ∨
    (∃ i φ, .at1 i φ ∈ BranchFormulas T b ∧ .at1 i (.neg φ) ∈ BranchFormulas T b) ∨
    (∃ a φ, .at2 a φ ∈ BranchFormulas T b ∧ .at2 a (.neg φ) ∈ BranchFormulas T b)

/-- Definitional expansion of `IsClosedBranch`. -/
lemma isClosedBranch_def (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    IsClosedBranch T b =
      ((∃ i a φ, .at1 i (.at2 a φ) ∈ BranchFormulas T b ∧
          .at1 i (.at2 a (.neg φ)) ∈ BranchFormulas T b) ∨
        (∃ i φ, .at1 i φ ∈ BranchFormulas T b ∧ .at1 i (.neg φ) ∈ BranchFormulas T b) ∨
        (∃ a φ, .at2 a φ ∈ BranchFormulas T b ∧ .at2 a (.neg φ) ∈ BranchFormulas T b)) := rfl

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, `IsClosedBranch`
is equivalent to `IsClosedEntries nd.entries`. -/
theorem isClosedBranch_finite_iff {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) :
    IsClosedBranch T (.finite p) ↔ IsClosedEntries nd.entries := by
  simp only [isClosedBranch_def, isClosedEntries_def, branchFormulas_finite_iff hT hp]

/-- A tableau is closed if every maximal branch in it is closed. -/
def IsClosedTableau (T : List Bool → Option (TableauNode P N₁ N₂)) : Prop :=
  ∀ b : BranchPath, IsMaximalBranch T b → IsClosedBranch T b

/-- Definitional expansion of `IsClosedTableau`. -/
lemma isClosedTableau_def (T : List Bool → Option (TableauNode P N₁ N₂)) :
    IsClosedTableau T = (∀ b : BranchPath, IsMaximalBranch T b → IsClosedBranch T b) := rfl

/-- Every maximal branch of a closed derivation tableau is finite. -/
theorem closedTableau_branches_finite {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (hclosed : IsClosedTableau T) {b : BranchPath} (hb : IsMaximalBranch T b) :
    ∃ p : List Bool, b = .finite p := by
  cases b with
  | finite p => exact ⟨p, rfl⟩
  | infinite f =>
    exfalso
    have hf : IsBranch T (.infinite f) := hb.isBranch
    have hcontra : ∀ {φ₁ φ₂ : HplFormula P N₁ N₂},
        φ₁ ∈ BranchFormulas T (.infinite f) → φ₂ ∈ BranchFormulas T (.infinite f) →
        ∃ N ndN, T (prefixList f N) = some ndN ∧
          TabEntry.hasFormula ndN.entries φ₁ ∧ TabEntry.hasFormula ndN.entries φ₂ := by
      intro φ₁ φ₂ h₁ h₂
      obtain ⟨acc₁, he₁⟩ := (mem_branchFormulas_iff T (.infinite f) φ₁).mp h₁
      obtain ⟨acc₂, he₂⟩ := (mem_branchFormulas_iff T (.infinite f) φ₂).mp h₂
      obtain ⟨m₁, hm₁⟩ := mem_branchSet_prefix_of_infinite hT hf he₁
      obtain ⟨m₂, hm₂⟩ := mem_branchSet_prefix_of_infinite hT hf he₂
      obtain ⟨nd₁, hN₁, mem₁⟩ := hm₁ (max m₁ m₂) (le_max_left m₁ m₂)
      obtain ⟨nd₂, hN₂, mem₂⟩ := hm₂ (max m₁ m₂) (le_max_right m₁ m₂)
      rw [hN₁] at hN₂; cases hN₂
      exact ⟨max m₁ m₂, nd₁, hN₁, TabEntry.hasFormula_iff.mpr ⟨acc₁, mem₁⟩,
        TabEntry.hasFormula_iff.mpr ⟨acc₂, mem₂⟩⟩
    have hex : ∃ N ndN, T (prefixList f N) = some ndN ∧ IsClosedEntries ndN.entries := by
      rcases hclosed (.infinite f) hb with ⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, h₁, h₂⟩ | ⟨a, φ, h₁, h₂⟩
      · obtain ⟨N, ndN, hN, hf₁, hf₂⟩ := hcontra h₁ h₂
        exact ⟨N, ndN, hN, Or.inl ⟨i, a, φ, hf₁, hf₂⟩⟩
      · obtain ⟨N, ndN, hN, hf₁, hf₂⟩ := hcontra h₁ h₂
        exact ⟨N, ndN, hN, Or.inr (Or.inl ⟨i, φ, hf₁, hf₂⟩)⟩
      · obtain ⟨N, ndN, hN, hf₁, hf₂⟩ := hcontra h₁ h₂
        exact ⟨N, ndN, hN, Or.inr (Or.inr ⟨a, φ, hf₁, hf₂⟩)⟩
    obtain ⟨N, ndN, hN, hclosedN⟩ := hex
    obtain ⟨ndNext, hnext⟩ := Option.isSome_iff_exists.mp (hf (N + 1))
    rw [prefixList_succ] at hnext
    rcases hT.2.2 (prefixList f N) ndN hN with ⟨hF, hT'⟩ | ⟨hopen, _⟩
    · cases hfn : f N <;> [rw [hfn, hF] at hnext; rw [hfn, hT'] at hnext] <;> cases hnext
    · exact hopen hclosedN

/-- Every finite leaf of a closed derivation tableau has closed entries. -/
theorem isClosedEntries_of_isClosedTableau_leaf {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (hclosed : IsClosedTableau T) {p : List Bool} {nd : TableauNode P N₁ N₂}
    (hp : T p = some nd) (hF : T (p ++ [false]) = none) (hT' : T (p ++ [true]) = none) :
    IsClosedEntries nd.entries :=
  (isClosedBranch_finite_iff hT hp).mp (hclosed (.finite p) ⟨by rw [hp]; rfl, hF, hT'⟩)

/-- Every closed derivation tableau is maximal (vacuously having no open leaves). -/
theorem isMaximalTableau_of_isClosedTableau {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    (hclosed : IsClosedTableau T) : IsMaximalTableau c r T :=
  ⟨hT, fun _ _ hp hF hT' hopen _ ↦
    hopen (isClosedEntries_of_isClosedTableau_leaf hT hclosed hp hF hT')⟩

/-- Formula provability in calculus `c`: there exist fresh nominals `i ∉ φ.noms1` and
`a ∉ φ.noms2` and a closed derivation tableau rooted at `@_i @_a ¬φ`. -/
def Provable (c : HybridCalculus) (φ : HplFormula P N₁ N₂) : Prop :=
  ∃ (i : N₁) (a : N₂), i ∉ φ.noms1 ∧ a ∉ φ.noms2 ∧
    ∃ T : List Bool → Option (TableauNode P N₁ N₂),
      IsDerivationTableau c (.at1 i (.at2 a (.neg φ))) T ∧ IsClosedTableau T

/-- Definitional expansion of `Provable`. -/
lemma provable_def (c : HybridCalculus) (φ : HplFormula P N₁ N₂) :
    Provable c φ = (∃ (i : N₁) (a : N₂), i ∉ φ.noms1 ∧ a ∉ φ.noms2 ∧
      ∃ T : List Bool → Option (TableauNode P N₁ N₂),
        IsDerivationTableau c (.at1 i (.at2 a (.neg φ))) T ∧ IsClosedTableau T) := rfl

/-- Formula provability in calculus `c` is equivalent to the existence of fresh nominals
`i ∉ φ.noms1` and `a ∉ φ.noms2` and a closed maximal derivation tableau rooted at
`@_i @_a ¬φ`. -/
theorem provable_iff_exists_isMaximalTableau (c : HybridCalculus)
    (φ : HplFormula P N₁ N₂) :
    Provable c φ ↔
      ∃ (i : N₁) (a : N₂), i ∉ φ.noms1 ∧ a ∉ φ.noms2 ∧
        ∃ T : List Bool → Option (TableauNode P N₁ N₂),
          IsMaximalTableau c (.at1 i (.at2 a (.neg φ))) T ∧ IsClosedTableau T := by
  rw [provable_def]
  refine exists_congr fun i ↦ exists_congr fun a ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun T ↦ ⟨fun ⟨hT, hcl⟩ ↦
      ⟨isMaximalTableau_of_isClosedTableau hT hcl, hcl⟩,
      fun ⟨hmax, hcl⟩ ↦ ⟨hmax.1, hcl⟩⟩

/-- Sequent provability `Γ ⊢ Δ` in calculus `c`, defined via provability of `⋀ Γ → ⋁ Δ`. -/
noncomputable def SequentProvable [Nonempty P] (c : HybridCalculus)
    (Γ Δ : Finset (HplFormula P N₁ N₂)) : Prop :=
  Provable c (.imp (.conjFinset Γ) (.disjFinset Δ))

/-- Definitional expansion of `SequentProvable`. -/
lemma sequentProvable_def [Nonempty P] (c : HybridCalculus)
    (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    SequentProvable c Γ Δ = Provable c (.imp (.conjFinset Γ) (.disjFinset Δ)) := rfl

private lemma noms1_subset_conjList [Nonempty P] :
    ∀ {l : List (HplFormula P N₁ N₂)} {γ : HplFormula P N₁ N₂},
      γ ∈ l → γ.noms1 ⊆ (conjList l).noms1
  | [], _, h => by cases h
  | [_], γ, h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact Set.Subset.rfl
  | φ :: ψ :: tl, γ, h => by
    rw [conjList_cons_cons, noms1_and]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Set.subset_union_left
    · exact (noms1_subset_conjList htl).trans Set.subset_union_right

private lemma noms1_subset_disjList [Nonempty P] :
    ∀ {l : List (HplFormula P N₁ N₂)} {δ : HplFormula P N₁ N₂},
      δ ∈ l → δ.noms1 ⊆ (disjList l).noms1
  | [], _, h => by cases h
  | [_], δ, h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact Set.Subset.rfl
  | φ :: ψ :: tl, δ, h => by
    rw [disjList_cons_cons, noms1_or]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Set.subset_union_left
    · exact (noms1_subset_disjList htl).trans Set.subset_union_right

private lemma noms2_subset_conjList [Nonempty P] :
    ∀ {l : List (HplFormula P N₁ N₂)} {γ : HplFormula P N₁ N₂},
      γ ∈ l → γ.noms2 ⊆ (conjList l).noms2
  | [], _, h => by cases h
  | [_], γ, h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact Set.Subset.rfl
  | φ :: ψ :: tl, γ, h => by
    rw [conjList_cons_cons, noms2_and]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Set.subset_union_left
    · exact (noms2_subset_conjList htl).trans Set.subset_union_right

private lemma noms2_subset_disjList [Nonempty P] :
    ∀ {l : List (HplFormula P N₁ N₂)} {δ : HplFormula P N₁ N₂},
      δ ∈ l → δ.noms2 ⊆ (disjList l).noms2
  | [], _, h => by cases h
  | [_], δ, h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact Set.Subset.rfl
  | φ :: ψ :: tl, δ, h => by
    rw [disjList_cons_cons, noms2_or]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Set.subset_union_left
    · exact (noms2_subset_disjList htl).trans Set.subset_union_right

/-- Sequent provability `Γ ⊢ Δ` holds iff there exist fresh nominals `i`, `a` occurring in no
formula of `Γ` or `Δ` and a closed derivation tableau rooted at
`@_i @_a ¬(⋀ Γ → ⋁ Δ)`. -/
theorem sequentProvable_iff [Nonempty P] (c : HybridCalculus)
    (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    SequentProvable c Γ Δ ↔
      ∃ (i : N₁) (a : N₂),
        (∀ γ ∈ Γ, i ∉ γ.noms1) ∧ (∀ δ ∈ Δ, i ∉ δ.noms1) ∧
        (∀ γ ∈ Γ, a ∉ γ.noms2) ∧ (∀ δ ∈ Δ, a ∉ δ.noms2) ∧
        ∃ T : List Bool → Option (TableauNode P N₁ N₂),
          IsDerivationTableau c
            (.at1 i (.at2 a (.neg (.imp (.conjFinset Γ) (.disjFinset Δ))))) T ∧
          IsClosedTableau T := by
  rw [sequentProvable_def, provable_def]
  refine exists_congr fun i ↦ exists_congr fun a ↦ ?_
  have h1 : i ∉ (imp (conjFinset Γ) (disjFinset Δ)).noms1 ↔
      (∀ γ ∈ Γ, i ∉ γ.noms1) ∧ (∀ δ ∈ Δ, i ∉ δ.noms1) := by
    rw [noms1_imp, Set.mem_union, not_or]
    exact ⟨fun ⟨hG, hD⟩ ↦
        ⟨fun γ hγ hm ↦ hG (noms1_subset_conjList (Finset.mem_toList.mpr hγ) hm),
         fun δ hδ hm ↦ hD (noms1_subset_disjList (Finset.mem_toList.mpr hδ) hm)⟩,
      fun ⟨hG, hD⟩ ↦ ⟨notMem_noms1_conjFinset hG, notMem_noms1_disjFinset hD⟩⟩
  have h2 : a ∉ (imp (conjFinset Γ) (disjFinset Δ)).noms2 ↔
      (∀ γ ∈ Γ, a ∉ γ.noms2) ∧ (∀ δ ∈ Δ, a ∉ δ.noms2) := by
    rw [noms2_imp, Set.mem_union, not_or]
    exact ⟨fun ⟨hG, hD⟩ ↦
        ⟨fun γ hγ hm ↦ hG (noms2_subset_conjList (Finset.mem_toList.mpr hγ) hm),
         fun δ hδ hm ↦ hD (noms2_subset_disjList (Finset.mem_toList.mpr hδ) hm)⟩,
      fun ⟨hG, hD⟩ ↦ ⟨notMem_noms2_conjFinset hG, notMem_noms2_disjFinset hD⟩⟩
  simp only [h1, h2, and_assoc]

private lemma IsDerivationTableau.mono_step {c₁ c₂ : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hmap : ∀ (nd : TableauNode P N₁ N₂) (ch : List (TableauNode P N₁ N₂)),
      Step c₁ nd ch → Step c₂ nd ch)
    (hT : IsDerivationTableau c₁ r T) : IsDerivationTableau c₂ r T := by
  refine ⟨hT.1, hT.2.1, fun p nd hp ↦ ?_⟩
  rcases hT.2.2 p nd hp with hleaf | ⟨hopen, ⟨nd₁, hs, hF, hT'⟩ | ⟨ndL, ndR, hs, hF, hT'⟩⟩
  · exact Or.inl hleaf
  · exact Or.inr ⟨hopen, Or.inl ⟨nd₁, hmap _ _ hs, hF, hT'⟩⟩
  · exact Or.inr ⟨hopen, Or.inr ⟨ndL, ndR, hmap _ _ hs, hF, hT'⟩⟩

/-- Every $\mathbf{HdPL}$ derivation tableau is a $\mathbf{TAB}+Dec$ derivation tableau. -/
theorem IsDerivationTableau.tabDec_of_hdpl {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hdpl r T) : IsDerivationTableau .tabDec r T :=
  hT.mono_step fun _ _ hs ↦ hs.tabDec_of_hdpl

/-- Every $\mathbf{TAB}+Dec$ derivation tableau is a $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$
derivation tableau. -/
theorem IsDerivationTableau.tabDecBridge_of_tabDec {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .tabDec r T) : IsDerivationTableau .tabDecBridge r T :=
  hT.mono_step fun _ _ hs ↦ hs.tabDecBridge_of_tabDec

/-- Every formula provable in $\mathbf{HdPL}$ is provable in $\mathbf{TAB}+Dec$. -/
theorem Provable.tabDec_of_hdpl {φ : HplFormula P N₁ N₂} (h : Provable .hdpl φ) :
    Provable .tabDec φ :=
  let ⟨i, a, hi, ha, T, hT, hcl⟩ := h; ⟨i, a, hi, ha, T, hT.tabDec_of_hdpl, hcl⟩

/-- Every formula provable in $\mathbf{TAB}+Dec$ is provable in
$\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$. -/
theorem Provable.tabDecBridge_of_tabDec {φ : HplFormula P N₁ N₂} (h : Provable .tabDec φ) :
    Provable .tabDecBridge φ :=
  let ⟨i, a, hi, ha, T, hT, hcl⟩ := h; ⟨i, a, hi, ha, T, hT.tabDecBridge_of_tabDec, hcl⟩

/-- Every formula provable in $\mathbf{HdPL}$ is provable in
$\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$. -/
theorem Provable.tabDecBridge_of_hdpl {φ : HplFormula P N₁ N₂} (h : Provable .hdpl φ) :
    Provable .tabDecBridge φ := h.tabDec_of_hdpl.tabDecBridge_of_tabDec

end DerivationTableaux

section LinearChainAndExample

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Non-branching prefix derivation tree constructed from a list of nodes along the `false`
spine. -/
def chainTableau : List (TableauNode P N₁ N₂) → List Bool → Option (TableauNode P N₁ N₂)
  | [], _ => none
  | nd :: _, [] => some nd
  | _ :: tl, false :: p => chainTableau tl p
  | _ :: _, true :: _ => none

/-- Definitional expansion of `chainTableau`. -/
lemma chainTableau_def (nodes : List (TableauNode P N₁ N₂)) (p : List Bool) :
    chainTableau nodes p = match nodes, p with
      | [], _ => none | nd :: _, [] => some nd
      | _ :: tl, false :: q => chainTableau tl q | _ :: _, true :: _ => none := by
  cases nodes <;> cases p with | nil => rfl | cons b _ => cases b <;> rfl

/-- `chainTableau` on an empty node list returns `none`. -/
@[simp] theorem chainTableau_nil (p : List Bool) :
    chainTableau ([] : List (TableauNode P N₁ N₂)) p = none := rfl

/-- `chainTableau` at the root returns the head node. -/
@[simp] theorem chainTableau_cons_nil (nd : TableauNode P N₁ N₂)
    (tl : List (TableauNode P N₁ N₂)) : chainTableau (nd :: tl) [] = some nd := rfl

/-- `chainTableau` follows `false` down the tail. -/
@[simp] theorem chainTableau_cons_cons_false (nd : TableauNode P N₁ N₂)
    (tl : List (TableauNode P N₁ N₂)) (p : List Bool) :
    chainTableau (nd :: tl) (false :: p) = chainTableau tl p := rfl

/-- `chainTableau` returns `none` along any `true` step. -/
@[simp] theorem chainTableau_cons_cons_true (nd : TableauNode P N₁ N₂)
    (tl : List (TableauNode P N₁ N₂)) (p : List Bool) :
    chainTableau (nd :: tl) (true :: p) = none := rfl

private lemma chainTableau_none_append (nodes : List (TableauNode P N₁ N₂)) :
    ∀ p b, chainTableau nodes p = none → chainTableau nodes (p ++ [b]) = none := by
  induction nodes with
  | nil => intro _ _ _; rfl
  | cons _ tl ih =>
    intro p b hp
    cases p with | nil => simp at hp | cons hd q => cases hd <;> [exact ih q b hp; rfl]

private lemma chainTableau_steps {c : HybridCalculus} :
    ∀ (nodes : List (TableauNode P N₁ N₂)),
      List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes →
      ∀ p nd, chainTableau nodes p = some nd →
        (chainTableau nodes (p ++ [false]) = none ∧ chainTableau nodes (p ++ [true]) = none) ∨
        (¬ IsClosedEntries nd.entries ∧
          ((∃ nd₁, Step c nd [nd₁] ∧ chainTableau nodes (p ++ [false]) = some nd₁ ∧
              chainTableau nodes (p ++ [true]) = none) ∨
           (∃ ndL ndR, Step c nd [ndL, ndR] ∧ chainTableau nodes (p ++ [false]) = some ndL ∧
             chainTableau nodes (p ++ [true]) = some ndR)))
  | [], _, _, _, hp => by simp at hp
  | [_], _, p, _, hp => by
    cases p with
    | nil =>
      simp only [chainTableau_cons_nil, Option.some.injEq] at hp; subst hp; exact Or.inl ⟨rfl, rfl⟩
    | cons b _ => cases b <;> simp at hp
  | _ :: nd₁ :: tl, hchain, p, nd, hp => by
    cases p with
    | nil =>
      simp only [chainTableau_cons_nil, Option.some.injEq] at hp; subst hp
      rw [List.isChain_cons_cons] at hchain
      exact Or.inr ⟨hchain.1.1, Or.inl ⟨nd₁, hchain.1.2, rfl, rfl⟩⟩
    | cons b q =>
      cases b
      · rw [List.isChain_cons_cons] at hchain
        exact chainTableau_steps (nd₁ :: tl) hchain.2 q nd hp
      · simp at hp

private lemma chainTableau_length_lt :
    ∀ (nodes : List (TableauNode P N₁ N₂)) (p : List Bool) (nd : TableauNode P N₁ N₂),
      chainTableau nodes p = some nd → p.length < nodes.length
  | [], _, _, hp => by simp at hp
  | _ :: _, [], _, _ => Nat.zero_lt_succ _
  | _ :: tl, false :: q, nd, hp => Nat.succ_lt_succ (chainTableau_length_lt tl q nd hp)
  | _ :: _, true :: _, _, hp => by simp at hp

private lemma chainTableau_maximal_closed :
    ∀ (nodes : List (TableauNode P N₁ N₂)) (hne : nodes ≠ []),
      IsClosedEntries (nodes.getLast hne).entries → ∀ (p : List Bool),
      IsMaximalBranch (chainTableau nodes) (.finite p) →
      ∃ nd, chainTableau nodes p = some nd ∧ IsClosedEntries nd.entries
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [nd₀], _, hlast, p, hmax => by
    cases p with | nil => exact ⟨nd₀, rfl, hlast⟩ | cons b _ => cases b <;> simp at hmax
  | _ :: nd₁ :: tl, _, hlast, p, hmax => by
    cases p with
    | nil => rcases hmax with ⟨_, hF, _⟩; simp at hF
    | cons b q =>
      cases b
      · exact chainTableau_maximal_closed (nd₁ :: tl) (List.cons_ne_nil _ _) hlast q hmax
      · simp at hmax

/-- A chain of `Step c` transitions starting from `⟨[⟨r, false⟩], [], []⟩` and ending in a
closed entry list forms a valid closed derivation tableau. -/
theorem isDerivationTableau_and_closed_chainTableau {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    (nodes : List (TableauNode P N₁ N₂)) (hhead : nodes.head? = some ⟨[⟨r, false⟩], [], []⟩)
    (hchain : List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes)
    (hne : nodes ≠ []) (hlast : IsClosedEntries (nodes.getLast hne).entries) :
    IsDerivationTableau c r (chainTableau nodes) ∧ IsClosedTableau (chainTableau nodes) := by
  cases nodes with
  | nil => exact False.elim (hne rfl)
  | cons nd₀ tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have hT : IsDerivationTableau c r (chainTableau (nd₀ :: tl)) :=
      ⟨by simp [hhead], chainTableau_none_append (nd₀ :: tl), chainTableau_steps (nd₀ :: tl) hchain⟩
    refine ⟨hT, fun b hb ↦ ?_⟩
    cases b with
    | finite p =>
      obtain ⟨nd, hp, hcl⟩ := chainTableau_maximal_closed (nd₀ :: tl) hne hlast p hb
      exact (isClosedBranch_finite_iff hT hp).mpr hcl
    | infinite f =>
      exfalso
      obtain ⟨nd, hsome⟩ := Option.isSome_iff_exists.mp (hb (nd₀ :: tl).length)
      have hlt := chainTableau_length_lt (nd₀ :: tl) (prefixList f (nd₀ :: tl).length) nd hsome
      rw [prefixList_length] at hlt; exact Nat.lt_irrefl _ hlt

/-- The decreasing-frame axiom schema
$\diamondsuit_1 @_a \diamondsuit_2 b \to @_a \diamondsuit_2 b$ is provable in $\mathbf{TAB}+Dec$
over infinite nominal vocabularies. -/
theorem provable_tabDec_axDec [Infinite N₁] [Infinite N₂] (a b : N₂) :
    Provable .tabDec (.imp (.dia1 (.at2 a (.dia2 (.nom2 b)))) (.at2 a (.dia2 (.nom2 b))) :
      HplFormula P N₁ N₂) := by
  obtain ⟨i₀, _⟩ := exists_fresh_nom1 (∅ : Set N₁) Set.finite_empty
  obtain ⟨i₁, hi₁⟩ := exists_fresh_nom1 ({i₀} : Set N₁) (Set.finite_singleton i₀)
  obtain ⟨a₀, ha₀⟩ := exists_fresh_nom2 ({a, b} : Set N₂) ((Set.finite_singleton b).insert a)
  obtain ⟨a₁, ha₁⟩ := exists_fresh_nom2 ({a₀, a, b} : Set N₂)
    (((Set.finite_singleton b).insert a).insert a₀)
  have hi₁₀ : i₁ ≠ i₀ := by simpa using hi₁
  have hi₀₁ : i₀ ≠ i₁ := hi₁₀.symm
  have ha₀a : a₀ ≠ a := fun h ↦ ha₀ (by simp [h])
  have ha₀b : a₀ ≠ b := fun h ↦ ha₀ (by simp [h])
  have ha₁a₀ : a₁ ≠ a₀ := fun h ↦ ha₁ (by simp [h])
  have ha₁a : a₁ ≠ a := fun h ↦ ha₁ (by simp [h])
  have ha₁b : a₁ ≠ b := fun h ↦ ha₁ (by simp [h])
  let φ₁ : HplFormula P N₁ N₂ := .dia1 (.at2 a (.dia2 (.nom2 b)))
  let φ₂ : HplFormula P N₁ N₂ := .at2 a (.dia2 (.nom2 b))
  let e₀ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ (.neg (.imp φ₁ φ₂))), false⟩
  let e₁ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ (.and φ₁ (.neg φ₂))), false⟩
  let e₂ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ φ₁), false⟩
  let e₃ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ (.neg φ₂)), false⟩
  let e₄ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.dia1 (.nom1 i₁)), true⟩
  let e₅ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₀ φ₂), false⟩
  let e₆ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a (.neg (.dia2 (.nom2 b)))), false⟩
  let e₇ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a (.dia2 (.nom2 b))), false⟩
  let e₈ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a (.dia2 (.nom2 a₁))), true⟩
  let e₉ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₁ (.nom2 b)), false⟩
  let e₁₀ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a (.dia2 (.nom2 a₁))), true⟩
  let e₁₁ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₁ (.neg (.nom2 b))), false⟩
  let e₁₂ : TabEntry P N₁ N₂ := ⟨.at2 a₁ (.nom2 b), false⟩
  let e₁₃ : TabEntry P N₁ N₂ := ⟨.at2 a₁ (.neg (.nom2 b)), false⟩
  let nd₀ : TableauNode P N₁ N₂ := ⟨[e₀], [], []⟩
  let nd₁ := appendNew nd₀ [e₁]; let nd₂ := appendNew nd₁ [e₂, e₃]
  let nd₃ : TableauNode P N₁ N₂ := ⟨nd₂.entries ++ [e₄, e₅], [e₂.formula], []⟩
  let nd₄ := appendNew nd₃ [e₆]; let nd₅ := appendNew nd₄ [e₇]
  let nd₆ : TableauNode P N₁ N₂ := ⟨nd₅.entries ++ [e₈, e₉], nd₅.expandedDia1, [e₇.formula]⟩
  let nd₇ := appendNew nd₆ [e₁₀]; let nd₈ := appendNew nd₇ [e₁₁]
  let nd₉ := appendNew nd₈ [e₁₂]; let nd₁₀ := appendNew nd₉ [e₁₃]
  have hs₀ : Step .tabDec nd₀ [nd₁] := .negNeg .tabDec nd₀ i₀ a₀ (.and φ₁ (.neg φ₂)) false
    (by simp [nd₀, e₀, φ₁, φ₂, imp_def])
    (by simp [nd₀, e₀, φ₁, φ₂, imp_def])
  have hs₁ : Step .tabDec nd₁ [nd₂] := .and_of_notMem (nd := nd₁) (i := i₀) (a := a₀)
    (φ := φ₁) (ψ := .neg φ₂) (acc := false) (by simp [nd₁, e₁])
    (Or.inl (by simp [nd₁, nd₀, e₀, e₁, φ₁, φ₂, imp_def]))
  have hs₂ : Step .tabDec nd₂ [nd₃] := .dia1 .tabDec nd₂ i₀ i₁ a₀ (.at2 a (.dia2 (.nom2 b)))
    (by simp [nd₂, e₂, φ₁]) (by simp [nd₂, nd₁, nd₀])
    (by simp [nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, φ₁, φ₂, imp_def, hi₁₀])
  have hs₃ : Step .tabDec nd₃ [nd₄] := .negAt2 .tabDec nd₃ i₀ a₀ a (.dia2 (.nom2 b)) false
    (by simp [nd₃, nd₂, e₃, φ₂]) (by simp [nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅, φ₁, φ₂,
      imp_def, ha₀a.symm, hi₀₁])
  have hs₄ : Step .tabDec nd₄ [nd₅] := .at2 .tabDec nd₄ i₁ a₀ a (.dia2 (.nom2 b)) false
    (by simp [nd₄, nd₃, e₅, φ₂]) (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅, e₆,
      φ₁, φ₂, imp_def, ha₀a.symm, hi₁₀])
  have hs₅ : Step .tabDec nd₅ [nd₆] := .dia2d .tabDec nd₅ i₁ a a₁ (.nom2 b) (by decide)
    (by simp [nd₅, e₇]) (by simp [nd₅, nd₄, nd₃]) (by simp [nd₅, nd₄, nd₃, nd₂, nd₁, nd₀,
      e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, φ₁, φ₂, imp_def, ha₁a₀, ha₁a, ha₁b])
  have hs₆ : Step .tabDec nd₆ [nd₇] := .dec .tabDec nd₆ i₀ i₁ a a₁ (Or.inl rfl)
    (by simp [nd₆, nd₅, nd₄, nd₃, e₄]) (by simp [nd₆, e₈]) (by simp [nd₆, nd₅, nd₄, nd₃, nd₂,
      nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, φ₁, φ₂, imp_def, hi₀₁])
  have hs₇ : Step .tabDec nd₇ [nd₈] := .negDia2d .tabDec nd₇ i₀ a a₁ (.nom2 b) false true
    (by decide) (by simp [nd₇, nd₆, nd₅, nd₄, e₆]) (by simp [nd₇, e₁₀]) (by simp [nd₇, nd₆, nd₅,
      nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, φ₁, φ₂, imp_def, hi₀₁])
  have hs₈ : Step .tabDec nd₈ [nd₉] := .red2 .tabDec nd₈ i₁ a₁ (.nom2 b) false (by simp)
    (by simp [nd₈, nd₇, nd₆, e₉]) (by simp [nd₈, nd₇, nd₆, nd₅, nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁,
      e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁])
  have hs₉ : Step .tabDec nd₉ [nd₁₀] := .red2 .tabDec nd₉ i₀ a₁ (.neg (.nom2 b)) false (by simp)
    (by simp [nd₉, nd₈, e₁₁]) (by simp [nd₉, nd₈, nd₇, nd₆, nd₅, nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁,
      e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂])
  have hnd9 : nd₉.entries = [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂] := by
    simp [nd₉, nd₈, nd₇, nd₆, nd₅, nd₄, nd₃, nd₂, nd₁, nd₀]
  have hnot9 : ¬ IsClosedEntries nd₉.entries := by
    rw [hnd9]
    rintro (⟨i, a', ψ, h₁, h₂⟩ | ⟨i, ψ, h₁, h₂⟩ | ⟨a', ψ, h₁, h₂⟩)
    · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, h₂⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈,
        e₉, e₁₀, e₁₁, e₁₂, φ₁, φ₂, imp_def, TabEntry.mk.injEq, HplFormula.at1.injEq,
        HplFormula.at2.injEq, HplFormula.neg.injEq, reduceCtorEq, false_and, and_false,
        false_or] at h₂
      rcases h₂ with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ |
        ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩
      · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, φ₁, φ₂, imp_def] at h₁
      · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, φ₁, φ₂, imp_def,
          hi₁₀.symm] at h₁
      · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, ha₀a.symm, ha₁b.symm,
          hi₀₁] at h₁
      · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, hi₀₁] at h₁
    · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂] at h₂
    · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂] at h₂
  have hopen : ∀ {x y : TableauNode P N₁ N₂},
      Step .tabDec x [y] → ¬ IsClosedEntries y.entries → ¬ IsClosedEntries x.entries :=
    fun hs hy h ↦ hy (h.mono (hs.entries_subset List.mem_cons_self))
  have hnot8 := hopen hs₈ hnot9; have hnot7 := hopen hs₇ hnot8
  have hnot6 := hopen hs₆ hnot7; have hnot5 := hopen hs₅ hnot6
  have hnot4 := hopen hs₄ hnot5; have hnot3 := hopen hs₃ hnot4
  have hnot2 := hopen hs₂ hnot3; have hnot1 := hopen hs₁ hnot2
  have hnot0 := hopen hs₀ hnot1
  have hchain : List.IsChain (fun x y ↦ ¬ IsClosedEntries x.entries ∧ Step .tabDec x [y])
      [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅, nd₆, nd₇, nd₈, nd₉, nd₁₀] :=
    .cons_cons ⟨hnot0, hs₀⟩ (.cons_cons ⟨hnot1, hs₁⟩ (.cons_cons ⟨hnot2, hs₂⟩
      (.cons_cons ⟨hnot3, hs₃⟩ (.cons_cons ⟨hnot4, hs₄⟩ (.cons_cons ⟨hnot5, hs₅⟩
        (.cons_cons ⟨hnot6, hs₆⟩ (.cons_cons ⟨hnot7, hs₇⟩ (.cons_cons ⟨hnot8, hs₈⟩
          (.cons_cons ⟨hnot9, hs₉⟩ (.singleton _))))))))))
  have hlast : IsClosedEntries nd₁₀.entries := Or.inr <| Or.inr ⟨a₁, .nom2 b,
    TabEntry.hasFormula_iff.mpr ⟨false, by simp [nd₁₀, nd₉, e₁₂]⟩,
    TabEntry.hasFormula_iff.mpr ⟨false, by simp [nd₁₀, e₁₃]⟩⟩
  obtain ⟨hT, hclosed⟩ := isDerivationTableau_and_closed_chainTableau
    [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅, nd₆, nd₇, nd₈, nd₉, nd₁₀] rfl hchain
    (List.cons_ne_nil _ _) hlast
  exact ⟨i₀, a₀, by simp, by simp [ha₀a, ha₀b], _, hT, hclosed⟩

end LinearChainAndExample

end HplFormula

end Papers.arxiv_2210_09630
