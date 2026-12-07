module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

/-!
# Syntax, Bi-Relational Semantics, and Hilbert Soundness

This module formalizes Section 2.1 (syntax, bi-relational semantics, persistence, Hilbert
axiomatizations, and soundness) of Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar
Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard Lean axioms (with
canonical-model completeness in `Papers.arxiv_2210_17139.HilbertCompleteness` and formal
grammars in `Papers.arxiv_2210_17139.SequentDefs`).

## Main declarations

* `Papers.arxiv_2210_17139.ModalChar`: Partitioned alphabet $\Sigma = \Sigma^+ \cup \Sigma^-$
  with converse operation `ModalChar.conv` and string converse `strConv`.
* `Papers.arxiv_2210_17139.Formula`: Formula syntax $\mathcal{L}(\Sigma)$ with string modalities
  `Formula.boxStr`, `Formula.diaStr`, and finite list conjunction `Formula.listConj`.
* `Papers.arxiv_2210_17139.BiRelModel`: Bi-relational $\Sigma$-models satisfying (F1), (F2),
  (F3), and valuation monotonicity, with generalized string accessibility `BiRelModel.relStr`.
* `Papers.arxiv_2210_17139.Forces` and `Papers.arxiv_2210_17139.forces_persistence`:
  Semantic satisfaction relation $M, w \Vdash A$ and intuitionistic persistence.
* `Papers.arxiv_2210_17139.AxiomSchema`, `Papers.arxiv_2210_17139.IKmThm`, and
  `Papers.arxiv_2210_17139.IKmDerivable`: Hilbert axiomatization
  $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$, derivability from formula sets, and soundness
  (`ikmThm_sound`, `ikmDerivable_sound`).

## Source correspondence

* `def:bi-relational-model` -> `BiRelModel`, `BiRelModel.relStr`
* `def:semantic-clauses` -> `Forces`, `GloballyTrue`, `Valid`, `SemEntails`
* `lem:persistence` -> `forces_persistence`
* `def:axiomatization` -> `AxiomSchema`, `IKmThm`, `IKmBaseThm`, `IKmDerivable`
* `fig:axioms-related-conditions` -> `AxiomSchema.FrameCond`, `IsExtModel`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

universe u v w

/-! ### Section 2.1: Alphabet and String Converse -/

/-- A character in the partitioned modal alphabet $\Sigma = \Sigma^+ \cup \Sigma^-$, consisting of
forward characters `fwd a` and backward characters `bwd a`. -/
inductive ModalChar (α : Type*) : Type _
  | fwd (a : α) : ModalChar α
  | bwd (a : α) : ModalChar α
  deriving DecidableEq, Repr

/-- The forward part $\Sigma^+$ of the modal alphabet $\Sigma$. -/
def fwdPart (α : Type*) : Set (ModalChar α) := {x | ∃ a, x = .fwd a}

/-- The backward part $\Sigma^-$ of the modal alphabet $\Sigma$. -/
def bwdPart (α : Type*) : Set (ModalChar α) := {x | ∃ a, x = .bwd a}

/-- The converse operation $\overline{\cdot}$ on modal characters, swapping forward and backward
characters. -/
def ModalChar.conv {α : Type*} : ModalChar α → ModalChar α
  | .fwd a => .bwd a
  | .bwd a => .fwd a

/-- The converse operation on modal characters is an involution. -/
@[simp] theorem ModalChar.conv_conv {α : Type*} (x : ModalChar α) : x.conv.conv = x := by
  cases x <;> rfl

/-- Alias for `ModalChar.conv_conv`. -/
theorem conv_conv {α : Type*} (x : ModalChar α) : x.conv.conv = x := x.conv_conv

/-- No modal character is equal to its own converse. -/
theorem ModalChar.conv_ne_self {α : Type*} (x : ModalChar α) : x.conv ≠ x := by
  cases x <;> intro h <;> cases h

/-- Alias for `ModalChar.conv_ne_self`. -/
theorem conv_ne_self {α : Type*} (x : ModalChar α) : x.conv ≠ x := x.conv_ne_self

/-- The converse operation on modal characters is injective. -/
@[simp] theorem ModalChar.conv_inj {α : Type*} {x y : ModalChar α} : x.conv = y.conv ↔ x = y :=
  ⟨fun h => by simpa using congrArg ModalChar.conv h, fun h => by subst h; rfl⟩

/-- The forward and backward parts cover the entire alphabet $\Sigma = \Sigma^+ \cup \Sigma^-$. -/
theorem fwdPart_union_bwdPart (α : Type*) : fwdPart α ∪ bwdPart α = Set.univ := by
  ext x
  simp only [Set.mem_union, fwdPart, bwdPart, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  cases x with | fwd a => exact Or.inl ⟨a, rfl⟩ | bwd a => exact Or.inr ⟨a, rfl⟩

/-- The forward and backward parts of the alphabet are disjoint:
$\Sigma^+ \cap \Sigma^- = \emptyset$. -/
theorem fwdPart_inter_bwdPart (α : Type*) : fwdPart α ∩ bwdPart α = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, fwdPart, bwdPart, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨a, rfl⟩, ⟨b, h⟩⟩; cases h

/-- A character belongs to the forward part if and only if its converse belongs to the backward
part. -/
theorem mem_fwdPart_iff_conv_mem_bwdPart {α : Type*} (x : ModalChar α) :
    x ∈ fwdPart α ↔ x.conv ∈ bwdPart α := by
  cases x <;> simp [fwdPart, bwdPart, ModalChar.conv]

/-- A character belongs to the backward part if and only if its converse belongs to the forward
part. -/
theorem mem_bwdPart_iff_conv_mem_fwdPart {α : Type*} (x : ModalChar α) :
    x ∈ bwdPart α ↔ x.conv ∈ fwdPart α := by
  cases x <;> simp [fwdPart, bwdPart, ModalChar.conv]

/-- String converse operation $\overline{s}$, reversing the string and taking the converse of each
character. -/
def strConv {α : Type*} (s : List (ModalChar α)) : List (ModalChar α) :=
  s.reverse.map ModalChar.conv

/-- The converse of the empty string is the empty string. -/
@[simp] theorem strConv_nil {α : Type*} : strConv ([] : List (ModalChar α)) = [] := rfl

/-- The converse of a singleton string `[x]` is `[x.conv]`. -/
@[simp] theorem strConv_singleton {α : Type*} (x : ModalChar α) : strConv [x] = [x.conv] := rfl

/-- String converse on a `cons` cell appends the converse of the head character at the end. -/
@[simp] theorem strConv_cons {α : Type*} (x : ModalChar α) (s : List (ModalChar α)) :
    strConv (x :: s) = strConv s ++ [x.conv] := by simp [strConv]

/-- String converse reverses concatenation: $\overline{s t} = \overline{t}\,\overline{s}$. -/
@[simp] theorem strConv_append {α : Type*} (s t : List (ModalChar α)) :
    strConv (s ++ t) = strConv t ++ strConv s := by simp [strConv, List.map_append]

/-- String converse is an involution: $\overline{\overline{s}} = s$. -/
@[simp] theorem strConv_strConv {α : Type*} (s : List (ModalChar α)) :
    strConv (strConv s) = s := by
  induction s with | nil => rfl | cons x s ih => simp [ih]

/-- String converse preserves length. -/
@[simp] theorem length_strConv {α : Type*} (s : List (ModalChar α)) :
    (strConv s).length = s.length := by simp [strConv]

/-! ### Formula Syntax -/

/-- Formulas of the intuitionistic grammar logic language $\mathcal{L}(\Sigma)$ over propositional
atoms `P` and alphabet base `α`. -/
inductive Formula (P α : Type*) : Type _
  | atom (p : P) : Formula P α
  | bot : Formula P α
  | or (A B : Formula P α) : Formula P α
  | and (A B : Formula P α) : Formula P α
  | imp (A B : Formula P α) : Formula P α
  | dia (x : ModalChar α) (A : Formula P α) : Formula P α
  | box (x : ModalChar α) (A : Formula P α) : Formula P α
  deriving DecidableEq, Repr

/-- Intuitionistic negation $\neg A := A \supset \bot$. -/
def Formula.neg {P α : Type*} (A : Formula P α) : Formula P α := .imp A .bot

/-- Verum $\top := \bot \supset \bot$. -/
def Formula.top {P α : Type*} : Formula P α := .imp .bot .bot

/-- Biconditional $A \leftrightarrow B := (A \supset B) \land (B \supset A)$. -/
def Formula.iff {P α : Type*} (A B : Formula P α) : Formula P α := .and (.imp A B) (.imp B A)

/-- Complexity (connective count) $|A|$ of a formula $A \in \mathcal{L}(\Sigma)$. -/
def Formula.complexity {P α : Type*} : Formula P α → ℕ
  | .atom _ => 0
  | .bot => 0
  | .or A B => A.complexity + B.complexity + 1
  | .and A B => A.complexity + B.complexity + 1
  | .imp A B => A.complexity + B.complexity + 1
  | .dia _ A => A.complexity + 1
  | .box _ A => A.complexity + 1

@[simp] theorem Formula.complexity_atom {P α : Type*} (p : P) :
    (Formula.atom p : Formula P α).complexity = 0 := rfl
@[simp] theorem Formula.complexity_bot {P α : Type*} :
    (Formula.bot : Formula P α).complexity = 0 := rfl
@[simp] theorem Formula.complexity_or {P α : Type*} (A B : Formula P α) :
    (A.or B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp] theorem Formula.complexity_and {P α : Type*} (A B : Formula P α) :
    (A.and B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp] theorem Formula.complexity_imp {P α : Type*} (A B : Formula P α) :
    (A.imp B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp] theorem Formula.complexity_dia {P α : Type*} (x : ModalChar α) (A : Formula P α) :
    (A.dia x).complexity = A.complexity + 1 := rfl
@[simp] theorem Formula.complexity_box {P α : Type*} (x : ModalChar α) (A : Formula P α) :
    (A.box x).complexity = A.complexity + 1 := rfl

/-- Iterated box modality $[s]A$ along a string $s \in \Sigma^*$. -/
def Formula.boxStr {P α : Type*} : List (ModalChar α) → Formula P α → Formula P α
  | [], A => A
  | x :: s, A => .box x (Formula.boxStr s A)

/-- Iterated diamond modality $\langle s \rangle A$ along a string $s \in \Sigma^*$. -/
def Formula.diaStr {P α : Type*} : List (ModalChar α) → Formula P α → Formula P α
  | [], A => A
  | x :: s, A => .dia x (Formula.diaStr s A)

/-- Conjunction of a finite list of formulas, defaulting to $\top$ on the empty list. -/
def Formula.listConj {P α : Type*} : List (Formula P α) → Formula P α
  | [] => .top
  | A :: L => .and A (Formula.listConj L)


@[simp] theorem Formula.boxStr_nil {P α : Type*} (A : Formula P α) :
    Formula.boxStr [] A = A := rfl
@[simp] theorem Formula.boxStr_cons {P α : Type*} (x : ModalChar α) (s : List (ModalChar α))
    (A : Formula P α) : Formula.boxStr (x :: s) A = (Formula.boxStr s A).box x := rfl
@[simp] theorem Formula.boxStr_append {P α : Type*} (s t : List (ModalChar α)) (A : Formula P α) :
    Formula.boxStr (s ++ t) A = Formula.boxStr s (Formula.boxStr t A) := by
  induction s with | nil => rfl | cons x s ih => simp [ih]

@[simp] theorem Formula.diaStr_nil {P α : Type*} (A : Formula P α) :
    Formula.diaStr [] A = A := rfl
@[simp] theorem Formula.diaStr_cons {P α : Type*} (x : ModalChar α) (s : List (ModalChar α))
    (A : Formula P α) : Formula.diaStr (x :: s) A = (Formula.diaStr s A).dia x := rfl
@[simp] theorem Formula.diaStr_append {P α : Type*} (s t : List (ModalChar α)) (A : Formula P α) :
    Formula.diaStr (s ++ t) A = Formula.diaStr s (Formula.diaStr t A) := by
  induction s with | nil => rfl | cons x s ih => simp [ih]

@[simp] theorem Formula.listConj_nil {P α : Type*} :
    Formula.listConj ([] : List (Formula P α)) = Formula.top := rfl
@[simp] theorem Formula.listConj_cons {P α : Type*} (A : Formula P α) (L : List (Formula P α)) :
    Formula.listConj (A :: L) = A.and (Formula.listConj L) := rfl

/-! ### Bi-Relational Models and Generalized Accessibility -/

/-- A bi-relational $\Sigma$-model $M = (W, \leq, \{R_x \mid x \in \Sigma\}, V)$ over a preordered
nonempty set of worlds $W$, satisfying the intuitionistic confluence conditions (F1) and (F2),
the converse symmetry condition (F3), and valuation monotonicity. -/
structure BiRelModel (W P α : Type*) [Preorder W] where
  /-- The carrier of worlds is nonempty. -/
  nonempty : Nonempty W
  /-- Accessibility relation $R_x \subseteq W \times W$ indexed by modal characters. -/
  rel : ModalChar α → W → W → Prop
  /-- Propositional valuation $V : W \to 2^{\mathrm{Prop}}$. -/
  val : W → Set P
  /-- Condition (F1): if $w R_x v$ and $v \leq v'$, there exists $w'$ with $w \leq w'$ and
  $w' R_x v'$. -/
  f1 : ∀ x w v v', rel x w v → v ≤ v' → ∃ w', w ≤ w' ∧ rel x w' v'
  /-- Condition (F2): if $w \leq w'$ and $w R_x v$, there exists $v'$ with $w' R_x v'$ and
  $v \leq v'$. -/
  f2 : ∀ x w w' v, w ≤ w' → rel x w v → ∃ v', rel x w' v' ∧ v ≤ v'
  /-- Condition (F3): $w R_x u$ if and only if $u R_{\overline{x}} w$. -/
  f3 : ∀ x w u, rel x w u ↔ rel x.conv u w
  /-- Valuation monotonicity: if $w \leq u$, then $V(w) \subseteq V(u)$. -/
  val_mono : ∀ w u, w ≤ u → val w ⊆ val u

/-- Generalized accessibility relation $R_s$ along a string $s \in \Sigma^*$ in a bi-relational
model. -/
def BiRelModel.relStr {W P α : Type*} [Preorder W] (M : BiRelModel W P α) :
    List (ModalChar α) → W → W → Prop
  | [], w, u => w = u
  | x :: s, w, u => ∃ v, M.rel x w v ∧ M.relStr s v u

@[simp] theorem BiRelModel.relStr_nil {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (w u : W) : M.relStr [] w u ↔ w = u := Iff.rfl

@[simp] theorem BiRelModel.relStr_cons {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (x : ModalChar α) (s : List (ModalChar α)) (w u : W) :
    M.relStr (x :: s) w u ↔ ∃ v, M.rel x w v ∧ M.relStr s v u := Iff.rfl

theorem BiRelModel.relStr_singleton {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (x : ModalChar α) (w u : W) : M.relStr [x] w u ↔ M.rel x w u := by simp

/-- Generalized accessibility along a concatenation $s t$ factors through an intermediate world. -/
@[simp] theorem BiRelModel.relStr_append {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (s t : List (ModalChar α)) (w u : W) :
    M.relStr (s ++ t) w u ↔ ∃ v, M.relStr s w v ∧ M.relStr t v u := by
  induction s generalizing w with
  | nil => simp
  | cons x s ih =>
    simp only [List.cons_append, relStr_cons, ih]
    exact ⟨fun ⟨v₁, h₁, v₂, h₂, h₃⟩ => ⟨v₂, ⟨v₁, h₁, h₂⟩, h₃⟩,
      fun ⟨v₂, ⟨v₁, h₁, h₂⟩, h₃⟩ => ⟨v₁, h₁, v₂, h₂, h₃⟩⟩

/-- Generalized string accessibility satisfies condition (F1). -/
theorem BiRelModel.relStr_f1 {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (s : List (ModalChar α)) :
    ∀ w v v', M.relStr s w v → v ≤ v' → ∃ w', w ≤ w' ∧ M.relStr s w' v' := by
  induction s with
  | nil => rintro w v v' rfl hvv'; exact ⟨v', hvv', rfl⟩
  | cons x s ih =>
    rintro w v v' ⟨u, hwu, huv⟩ hvv'
    rcases ih u v v' huv hvv' with ⟨u', huu', hu'v'⟩
    rcases M.f1 x w u u' hwu huu' with ⟨w', hww', hw'u'⟩
    exact ⟨w', hww', u', hw'u', hu'v'⟩

/-- Generalized string accessibility satisfies condition (F2). -/
theorem BiRelModel.relStr_f2 {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (s : List (ModalChar α)) :
    ∀ w w' v, w ≤ w' → M.relStr s w v → ∃ v', M.relStr s w' v' ∧ v ≤ v' := by
  induction s with
  | nil => rintro w w' v hww' rfl; exact ⟨w', rfl, hww'⟩
  | cons x s ih =>
    rintro w w' v hww' ⟨u, hwu, huv⟩
    rcases M.f2 x w w' u hww' hwu with ⟨u', hw'u', huu'⟩
    rcases ih u u' v huu' huv with ⟨v', hu'v', hvv'⟩
    exact ⟨v', ⟨u', hw'u', hu'v'⟩, hvv'⟩

/-- Generalized string accessibility satisfies condition (F3) with respect to `strConv`. -/
theorem BiRelModel.relStr_f3 {W P α : Type*} [Preorder W] (M : BiRelModel W P α)
    (s : List (ModalChar α)) (w u : W) :
    M.relStr s w u ↔ M.relStr (strConv s) u w := by
  induction s generalizing w u with
  | nil => simp [eq_comm]
  | cons x s ih =>
    simp only [relStr_cons, strConv_cons, relStr_append]
    refine ⟨fun ⟨v, hwv, hvu⟩ => ⟨v, (ih v u).mp hvu, w, (M.f3 x w v).mp hwv, ?_⟩,
      fun ⟨v, huv, w', hvw', hw'w⟩ => ?_⟩
    · simp
    · simp only [relStr_nil] at hw'w
      subst hw'w
      exact ⟨v, (M.f3 x w' v).mpr hvw', (ih v u).mpr huv⟩

/-! ### Semantic Satisfaction and Persistence -/

/-- The satisfaction relation $M, w \Vdash A$ for formulas $A \in \mathcal{L}(\Sigma)$ at world $w$
in a bi-relational model $M$. -/
def Forces {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W) : Formula P α → Prop
  | .atom p => p ∈ M.val w
  | .bot => False
  | .or A B => Forces M w A ∨ Forces M w B
  | .and A B => Forces M w A ∧ Forces M w B
  | .imp A B => ∀ w', w ≤ w' → Forces M w' A → Forces M w' B
  | .dia x A => ∃ v, M.rel x w v ∧ Forces M v A
  | .box x A => ∀ w' v', w ≤ w' → M.rel x w' v' → Forces M v' A

@[simp] theorem forces_atom {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W) (p : P) :
    Forces M w (.atom p) ↔ p ∈ M.val w := Iff.rfl
@[simp] theorem forces_bot {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W) :
    Forces M w .bot ↔ False := Iff.rfl
@[simp] theorem forces_or {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (A B : Formula P α) : Forces M w (A.or B) ↔ Forces M w A ∨ Forces M w B := Iff.rfl
@[simp] theorem forces_and {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (A B : Formula P α) : Forces M w (A.and B) ↔ Forces M w A ∧ Forces M w B := Iff.rfl
@[simp] theorem forces_imp {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (A B : Formula P α) :
    Forces M w (A.imp B) ↔ ∀ w', w ≤ w' → Forces M w' A → Forces M w' B := Iff.rfl
@[simp] theorem forces_dia {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (x : ModalChar α) (A : Formula P α) :
    Forces M w (A.dia x) ↔ ∃ v, M.rel x w v ∧ Forces M v A := Iff.rfl
@[simp] theorem forces_box {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (x : ModalChar α) (A : Formula P α) :
    Forces M w (A.box x) ↔ ∀ w' v', w ≤ w' → M.rel x w' v' → Forces M v' A := Iff.rfl
@[simp] theorem forces_neg {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (A : Formula P α) : Forces M w A.neg ↔ ∀ w', w ≤ w' → ¬ Forces M w' A := Iff.rfl
@[simp] theorem forces_top {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W) :
    Forces M w Formula.top := fun _ _ h => False.elim h
@[simp] theorem forces_iff {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (w : W)
    (A B : Formula P α) :
    Forces M w (A.iff B) ↔
      (∀ w', w ≤ w' → Forces M w' A → Forces M w' B) ∧
      (∀ w', w ≤ w' → Forces M w' B → Forces M w' A) := Iff.rfl

/-- Intuitionistic persistence (monotonicity) of satisfaction: if $w \leq u$ and $M, w \Vdash A$,
then $M, u \Vdash A$. -/
theorem forces_persistence {W P α : Type*} [Preorder W] {M : BiRelModel W P α} {w u : W}
    (hwu : w ≤ u) {A : Formula P α} (h : Forces M w A) : Forces M u A := by
  induction A generalizing w u with
  | atom p => exact M.val_mono w u hwu h
  | bot => exact False.elim h
  | or A B ihA ihB => exact h.elim (fun hA => Or.inl (ihA hwu hA)) (fun hB => Or.inr (ihB hwu hB))
  | and A B ihA ihB => exact ⟨ihA hwu h.1, ihB hwu h.2⟩
  | imp _ _ _ _ => exact fun w' huw' hA => h w' (le_trans hwu huw') hA
  | dia x _ ih =>
    rcases h with ⟨v, hrel, hv⟩
    rcases M.f2 x w u v hwu hrel with ⟨v', hrel', hvv'⟩
    exact ⟨v', hrel', ih hvv' hv⟩
  | box _ _ _ => exact fun w' v' huw' hrel => h w' v' (le_trans hwu huw') hrel

/-- Satisfaction of an iterated diamond formula $\langle s \rangle A$ is characterized by the
generalized string accessibility relation $R_s$. -/
theorem forces_diaStr_iff {W P α : Type*} [Preorder W] {M : BiRelModel W P α} {w : W}
    (s : List (ModalChar α)) (A : Formula P α) :
    Forces M w (Formula.diaStr s A) ↔ ∃ v, M.relStr s w v ∧ Forces M v A := by
  induction s generalizing w with
  | nil => simp
  | cons x s ih =>
    simp only [Formula.diaStr_cons, forces_dia, ih, BiRelModel.relStr_cons]
    exact ⟨fun ⟨u, hwu, v, huv, hv⟩ => ⟨v, ⟨u, hwu, huv⟩, hv⟩,
      fun ⟨v, ⟨u, hwu, huv⟩, hv⟩ => ⟨u, hwu, v, huv, hv⟩⟩

/-- Satisfaction of an iterated box formula $[s]A$ is characterized by the generalized string
accessibility relation $R_s$. -/
theorem forces_boxStr_iff {W P α : Type*} [Preorder W] {M : BiRelModel W P α} {w : W}
    (s : List (ModalChar α)) (A : Formula P α) :
    Forces M w (Formula.boxStr s A) ↔
      ∀ w' v', w ≤ w' → M.relStr s w' v' → Forces M v' A := by
  induction s generalizing w with
  | nil =>
    simp only [Formula.boxStr_nil, BiRelModel.relStr_nil]
    exact ⟨by rintro h w' v' hww' rfl; exact forces_persistence hww' h,
      fun h => h w w le_rfl rfl⟩
  | cons x s ih =>
    simp only [Formula.boxStr_cons, forces_box, ih, BiRelModel.relStr_cons]
    refine ⟨by rintro h w' v' hww' ⟨u, hw'u, huv'⟩; exact h w' u hww' hw'u u v' le_rfl huv', ?_⟩
    intro h w' u hww' hw'u u' v' huu' hu'v'
    rcases M.f1 x w' u u' hw'u huu' with ⟨w'', hw'w'', hw''u'⟩
    exact h w'' v' (le_trans hww' hw'w'') ⟨u', hw''u', hu'v'⟩

/-- Satisfaction of a finite list conjunction `Formula.listConj L` holds if and only if every
member of `L` is satisfied. -/
theorem forces_listConj_iff {W P α : Type*} [Preorder W] {M : BiRelModel W P α} {w : W}
    (L : List (Formula P α)) :
    Forces M w (Formula.listConj L) ↔ ∀ B ∈ L, Forces M w B := by
  induction L with | nil => simp | cons B L ih => simp [ih]

/-! ### Axiomatization and Semantic Extensions -/

/-- Axiom schemas extending the base intuitionistic grammar logic $\mathsf{IKm}(\Sigma)$:
seriality axioms $(D_x)$ and intuitionistic path axioms $(I_x^s)$. -/
inductive AxiomSchema (α : Type*) : Type _
  | ser (x : ModalChar α) : AxiomSchema α
  | ipa (s : List (ModalChar α)) (x : ModalChar α) : AxiomSchema α
  deriving DecidableEq, Repr

/-- Reflexivity path axiom schema $(T_x) := (I_x^\varepsilon)$. -/
def axiomT {α : Type*} (x : ModalChar α) : AxiomSchema α := .ipa [] x
/-- Transitivity path axiom schema $(4_x) := (I_x^{x x})$. -/
def axiom4 {α : Type*} (x : ModalChar α) : AxiomSchema α := .ipa [x, x] x
/-- Symmetry path axiom schema $(B_x) := (I_x^{\overline{x}})$. -/
def axiomB {α : Type*} (x : ModalChar α) : AxiomSchema α := .ipa [x.conv] x
/-- Euclideanity path axiom schema $(5_x) := (I_x^{\overline{x} x})$. -/
def axiom5 {α : Type*} (x : ModalChar α) : AxiomSchema α := .ipa [x.conv, x] x

/-- Formula instance of an extension axiom schema applied to a formula $A$. -/
def AxiomSchema.instantiate {P α : Type*} : AxiomSchema α → Formula P α → Formula P α
  | .ser x, A => (A.box x).imp (A.dia x)
  | .ipa s x, A =>
      ((Formula.diaStr s A).imp (A.dia x)).and ((A.box x).imp (Formula.boxStr s A))

/-- Hilbert theoremhood $\vdash A$ in the intuitionistic grammar logic
$\mathcal{H}\mathsf{IKm}(\Sigma, \mathcal{A})$. -/
inductive IKmThm {P α : Type*} (𝒜 : Set (AxiomSchema α)) : Formula P α → Prop
  | axK (A B : Formula P α) : IKmThm 𝒜 (A.imp (B.imp A))
  | axS (A B C : Formula P α) :
      IKmThm 𝒜 ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | andElimL (A B : Formula P α) : IKmThm 𝒜 ((A.and B).imp A)
  | andElimR (A B : Formula P α) : IKmThm 𝒜 ((A.and B).imp B)
  | andIntro (A B : Formula P α) : IKmThm 𝒜 (A.imp (B.imp (A.and B)))
  | orIntroL (A B : Formula P α) : IKmThm 𝒜 (A.imp (A.or B))
  | orIntroR (A B : Formula P α) : IKmThm 𝒜 (B.imp (A.or B))
  | orElim (A B C : Formula P α) :
      IKmThm 𝒜 ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | exFalso (A : Formula P α) : IKmThm 𝒜 (Formula.bot.imp A)
  | axA1 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.imp B).box x).imp ((A.box x).imp (B.box x)))
  | axA2 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.and B).box x).iff ((A.box x).and (B.box x)))
  | axA3 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.or B).dia x).iff ((A.dia x).or (B.dia x)))
  | axA4 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.imp B).box x).imp ((A.dia x).imp (B.dia x)))
  | axA5 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.box x).and (B.dia x)).imp ((A.and B).dia x))
  | axA6 (x : ModalChar α) : IKmThm 𝒜 ((Formula.bot.dia x).neg)
  | axA7 (x : ModalChar α) (A : Formula P α) :
      IKmThm 𝒜 ((A.imp ((A.dia x.conv).box x)).and (((A.box x.conv).dia x).imp A))
  | axA8 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.dia x).imp (B.box x)).imp ((A.imp B).box x))
  | axA9 (x : ModalChar α) (A B : Formula P α) :
      IKmThm 𝒜 (((A.imp B).dia x).imp ((A.box x).imp (B.dia x)))
  | axExt {ax : AxiomSchema α} (hax : ax ∈ 𝒜) (A : Formula P α) :
      IKmThm 𝒜 (ax.instantiate A)
  | mp {A B : Formula P α} : IKmThm 𝒜 A → IKmThm 𝒜 (A.imp B) → IKmThm 𝒜 B
  | nec (x : ModalChar α) {A : Formula P α} : IKmThm 𝒜 A → IKmThm 𝒜 (A.box x)

/-- Theoremhood in the base intuitionistic grammar logic $\mathcal{H}\mathsf{IKm}(\Sigma)$. -/
def IKmBaseThm {P α : Type*} (A : Formula P α) : Prop := IKmThm (∅ : Set (AxiomSchema α)) A

/-- Derivability $\mathscr{A} \vdash A$ of a formula $A$ from a set of assumptions
$\mathscr{A} \subseteq \mathcal{L}(\Sigma)$ in $\mathcal{H}\mathsf{IKm}(\Sigma, \mathcal{A})$. -/
def IKmDerivable {P α : Type*} (𝒜 : Set (AxiomSchema α)) (Γ : Set (Formula P α))
    (A : Formula P α) : Prop :=
  ∃ L : List (Formula P α), (∀ B ∈ L, B ∈ Γ) ∧ IKmThm 𝒜 ((Formula.listConj L).imp A)

/-- First-order frame condition on a bi-relational model corresponding to an extension axiom
schema. -/
def AxiomSchema.FrameCond {W P α : Type*} [Preorder W] (M : BiRelModel W P α) :
    AxiomSchema α → Prop
  | .ser x => ∀ w, ∃ u, M.rel x w u
  | .ipa s x => ∀ w u, M.relStr s w u → M.rel x w u

/-- A bi-relational $(\Sigma, \mathcal{A})$-model is a bi-relational $\Sigma$-model satisfying the
frame condition associated with every axiom schema in $\mathcal{A}$. -/
def IsExtModel {W P α : Type*} [Preorder W] (𝒜 : Set (AxiomSchema α))
    (M : BiRelModel W P α) : Prop :=
  ∀ ax ∈ 𝒜, ax.FrameCond M

/-- A formula $A$ is globally true on a bi-relational model $M$, written $M \Vdash A$, if it holds
at every world of $M$. -/
def GloballyTrue {W P α : Type*} [Preorder W] (M : BiRelModel W P α) (A : Formula P α) : Prop :=
  ∀ u : W, Forces M u A

/-- A formula $A$ is $(\Sigma, \mathcal{A})$-valid, written $\Vdash A$, if it is globally true on
every bi-relational $(\Sigma, \mathcal{A})$-model. -/
def Valid {P : Type u} {α : Type v} (𝒜 : Set (AxiomSchema α)) (A : Formula P α) : Prop :=
  ∀ (W : Type (max u v)) [Preorder W] (M : BiRelModel W P α),
    IsExtModel 𝒜 M → GloballyTrue M A

/-- Semantic consequence $\mathscr{A} \Vdash A$ over bi-relational
$(\Sigma, \mathcal{A})$-models. -/
def SemEntails {P : Type u} {α : Type v} (𝒜 : Set (AxiomSchema α))
    (Γ : Set (Formula P α)) (A : Formula P α) : Prop :=
  ∀ (W : Type (max u v)) [Preorder W] (M : BiRelModel W P α),
    IsExtModel 𝒜 M → ∀ w : W, (∀ B ∈ Γ, Forces M w B) → Forces M w A

/-- The base axiomatization coincides with the extension by the empty set of axiom schemas. -/
@[simp] theorem ikmThm_empty_eq {P α : Type*} (A : Formula P α) :
    IKmThm (∅ : Set (AxiomSchema α)) A ↔ IKmBaseThm A := Iff.rfl

/-- Every bi-relational $\Sigma$-model is a bi-relational $(\Sigma, \emptyset)$-model. -/
@[simp] theorem isExtModel_empty_iff {W P α : Type*} [Preorder W] (M : BiRelModel W P α) :
    IsExtModel (∅ : Set (AxiomSchema α)) M ↔ True := by simp [IsExtModel]

/-! ### Soundness of $\mathcal{H}\mathsf{IKm}(\Sigma, \mathcal{A})$ -/

/-- Every theorem of $\mathcal{H}\mathsf{IKm}(\Sigma, \mathcal{A})$ is globally true in any
bi-relational $(\Sigma, \mathcal{A})$-model. -/
theorem ikmThm_sound {W : Type w} {P : Type u} {α : Type v} [Preorder W]
    {𝒜 : Set (AxiomSchema α)} {M : BiRelModel W P α} (hM : IsExtModel 𝒜 M)
    {A : Formula P α} (h : IKmThm 𝒜 A) : GloballyTrue M A := by
  induction h with
  | axK => exact fun w w₁ _ hA w₂ hw₁₂ _ => forces_persistence hw₁₂ hA
  | axS =>
    exact fun w w₁ _ h₁ w₂ hw₁₂ h₂ w₃ hw₂₃ hA =>
      h₁ w₃ (le_trans hw₁₂ hw₂₃) hA w₃ le_rfl (h₂ w₃ hw₂₃ hA)
  | andElimL => exact fun _ _ _ hAB => hAB.1
  | andElimR => exact fun _ _ _ hAB => hAB.2
  | andIntro => exact fun _ _ _ hA _ hw₁₂ hB => ⟨forces_persistence hw₁₂ hA, hB⟩
  | orIntroL => exact fun _ _ _ hA => Or.inl hA
  | orIntroR => exact fun _ _ _ hB => Or.inr hB
  | orElim =>
    intro _ _ _ hAC _ hw₁₂ hBC w₃ hw₂₃ hAB
    exact hAB.elim (fun hA => hAC w₃ (le_trans hw₁₂ hw₂₃) hA) (fun hB => hBC w₃ hw₂₃ hB)
  | exFalso => exact fun _ _ _ hbot => False.elim hbot
  | axA1 =>
    exact fun _ _ _ hAB _ hw₁₂ hA w₃ v₃ hw₂₃ hrel =>
      hAB w₃ v₃ (le_trans hw₁₂ hw₂₃) hrel v₃ le_rfl (hA w₃ v₃ hw₂₃ hrel)
  | axA2 =>
    exact fun _ => ⟨fun _ _ hAB => ⟨fun w₂ v₂ hw hrel => (hAB w₂ v₂ hw hrel).1,
      fun w₂ v₂ hw hrel => (hAB w₂ v₂ hw hrel).2⟩,
      fun _ _ hAB w₂ v₂ hw hrel => ⟨hAB.1 w₂ v₂ hw hrel, hAB.2 w₂ v₂ hw hrel⟩⟩
  | axA3 =>
    intro _
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨v, hrel, hAB⟩
      exact hAB.elim (fun hA => Or.inl ⟨v, hrel, hA⟩) (fun hB => Or.inr ⟨v, hrel, hB⟩)
    · rintro _ _ (⟨v, hrel, hA⟩ | ⟨v, hrel, hB⟩)
      · exact ⟨v, hrel, Or.inl hA⟩
      · exact ⟨v, hrel, Or.inr hB⟩
  | axA4 =>
    rintro _ _ _ hAB _ hw₁₂ ⟨v₂, hrel, hA⟩
    exact ⟨v₂, hrel, hAB _ v₂ hw₁₂ hrel v₂ le_rfl hA⟩
  | axA5 => rintro _ w₁ _ ⟨hA, v, hrel, hB⟩; exact ⟨v, hrel, hA w₁ v le_rfl hrel, hB⟩
  | axA6 => rintro _ _ _ ⟨_, _, hbot⟩; exact hbot
  | axA7 x =>
    exact fun _ => ⟨fun _ _ hA w₂ v₂ hw₁₂ hrel =>
      ⟨w₂, (M.f3 x w₂ v₂).mp hrel, forces_persistence hw₁₂ hA⟩,
      by rintro w₁ _ ⟨v, hrel, hv⟩; exact hv v w₁ le_rfl ((M.f3 x w₁ v).mp hrel)⟩
  | axA8 x =>
    intro _ _ _ h w₂ v₂ hw₁₂ hrel v₃ hv₂₃ hA
    rcases M.f1 x w₂ v₂ v₃ hrel hv₂₃ with ⟨w₃, hw₂₃, hrel₃⟩
    exact h w₃ (le_trans hw₁₂ hw₂₃) ⟨v₃, hrel₃, hA⟩ w₃ v₃ le_rfl hrel₃
  | axA9 x =>
    rintro _ w₁ _ ⟨v₁, hrel₁, hAB⟩ w₂ hw₁₂ hboxA
    rcases M.f2 x w₁ w₂ v₁ hw₁₂ hrel₁ with ⟨v₂, hrel₂, hv₁₂⟩
    exact ⟨v₂, hrel₂, hAB v₂ hv₁₂ (hboxA w₂ v₂ le_rfl hrel₂)⟩
  | @axExt ax hax A =>
    intro _
    have hcond := hM ax hax
    cases ax with
    | ser x =>
      intro w₁ _ hbox
      rcases hcond w₁ with ⟨v₁, hrel⟩
      exact ⟨v₁, hrel, hbox w₁ v₁ le_rfl hrel⟩
    | ipa s x =>
      refine ⟨fun w₁ _ hdia => ?_, fun w₁ _ hbox => ?_⟩
      · rcases (forces_diaStr_iff s A).mp hdia with ⟨v₁, hrelS, hA⟩
        exact ⟨v₁, hcond w₁ v₁ hrelS, hA⟩
      · exact (forces_boxStr_iff s A).mpr fun w₂ v₂ hw₁₂ hrelS =>
          hbox w₂ v₂ hw₁₂ (hcond w₂ v₂ hrelS)
  | mp _ _ ihA ihAB => exact fun w => ihAB w w le_rfl (ihA w)
  | nec _ _ ih => exact fun _ _ v' _ _ => ih v'

/-- Strong soundness of $\mathcal{H}\mathsf{IKm}(\Sigma, \mathcal{A})$ with respect to any
bi-relational $(\Sigma, \mathcal{A})$-model. -/
theorem ikmDerivable_sound {W : Type w} {P : Type u} {α : Type v} [Preorder W]
    {𝒜 : Set (AxiomSchema α)} {M : BiRelModel W P α} (hM : IsExtModel 𝒜 M)
    {Γ : Set (Formula P α)} {A : Formula P α} (h : IKmDerivable 𝒜 Γ A)
    {w : W} (hw : ∀ B ∈ Γ, Forces M w B) : Forces M w A := by
  rcases h with ⟨L, hL, hthm⟩
  exact ikmThm_sound hM hthm w w le_rfl ((forces_listConj_iff L).mpr fun B hB => hw B (hL B hB))

end Papers.arxiv_2210_17139
