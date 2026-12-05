module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Moss, Brynn Harrington, Emily Hoppe,
   "Parsing Expression GLL", arXiv:2205.04600, https://arxiv.org/abs/2205.04600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Papers.arxiv_2205_04600.PEG
public import Papers.arxiv_2205_04600.Lexer

/-!
# Normalized PEGLL Grammars, Binary Subtree Representation (BSR), and Parse Trees

Formalization of Section 3 (`main.tex:99-113`), the normalized grammar and slot structure of
Section 4 (Figures 3-6 and 11, `main.tex:143-217`, `351-386`), and the exact bridge to both
`Papers.arxiv_2205_04600.PEG` and Mathlib's `ContextFreeGrammar` (`main.tex:50`).

## Main definitions

- `Papers.arxiv_2205_04600.Atom`, `RuleKind`, `RuleDef`, `PEGLLGrammar`: normalized grammar
  with top-level ordered (`τ₁ / ... / τ_p`) or unordered (`τ₁ | ... | τ_p`) alternates of atomic
  expressions (`a`, `Y`, `&Y`, `!Y`).
- `Papers.arxiv_2205_04600.AltMode` and `Slot`: grammar slots `X ::= α · β` (including
  `X_fail`/`X_pass` duplicate slots of Figure 11, synthesized failure slot `X ::= · ∅` of Figure 3,
  and completed empty slot `X ::= ε ·` of Figure 4).
- `Papers.arxiv_2205_04600.BSRElem`: 4-tuple `(slot, i, j, k)` with `ValidBounds` (`i ≤ j ≤ k`),
  `IsComplete`, `IsPredecessor`, `IsSuccessor`, `IsChild`, and `IsParent` (`main.tex:109-112`).
- `Papers.arxiv_2205_04600.ParseTree` and `SeqTree`: genuine derivation trees and BSR extraction
  `ParseTree.toBSR`.
- `Papers.arxiv_2205_04600.PEGLLGrammar.toPEG` and `PEGLLGrammar.ofCFGRules`: canonical embeddings
  between normalized PEGLL grammars, core `PEG`s, and Mathlib `ContextFreeGrammar`s.

## Main results

- `Papers.arxiv_2205_04600.ParseTree.toBSR_validBounds` and `toBSR_root_complete`: every
  derivation tree produces a valid BSR set whose elements satisfy `i ≤ j ≤ k` and whose root is a
  complete BSR element (`main.tex:109-111`).
- `Papers.arxiv_2205_04600.ParseTree.reconstruct_of_bsrClosed`: converse parse-tree
  reconstruction from predecessor- and child-closed BSR sets (`main.tex:112`).
- `Papers.arxiv_2205_04600.ofCFGRules_derives_iff_parseTree` and
  `Papers.arxiv_2205_04600.ofCFGRules_mem_language_iff`: exact equivalence between Mathlib's
  `ContextFreeGrammar.language` and `ParseTree` existence in the unordered-choice fragment.
-/

public section

namespace Papers.arxiv_2205_04600

universe u v

/-- Atomic expressions appearing inside normalized PEGLL sequence alternates
(Figure 6, `atom-expr-pattern`, `main.tex:197-217`). -/
inductive Atom (T : Type u) (NT : Type v) : Type (max u v)
  /-- Terminal symbol `a`. -/
  | term (a : T)
  /-- Nonterminal invocation `Y`. -/
  | nt (Y : NT)
  /-- Positive lookahead `&Y`. -/
  | andNt (Y : NT)
  /-- Negative lookahead `!Y`. -/
  | notNt (Y : NT)
  deriving Repr

/-- Computable `DecidableEq` on `Atom` for kernel evaluation of PEGLL runs. -/
instance {T : Type u} {NT : Type v} [DecidableEq T] [DecidableEq NT] :
    DecidableEq (Atom T NT) := fun a b ↦
  match a, b with
  | .term x, .term y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .nt x, .nt y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .andNt x, .andNt y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .notNt x, .notNt y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .term _, .nt _ | .term _, .andNt _ | .term _, .notNt _
  | .nt _, .term _ | .nt _, .andNt _ | .nt _, .notNt _
  | .andNt _, .term _ | .andNt _, .nt _ | .andNt _, .notNt _
  | .notNt _, .term _ | .notNt _, .nt _ | .notNt _, .andNt _ =>
    isFalse (by intro h; cases h)

/-- Top-level choice discipline of a nonterminal rule (`main.tex:71-72`, `148`, `364`). -/
inductive RuleKind : Type
  /-- Ordered choice `X ::= τ₁ / ... / τ_p` (Figure 3, `main.tex:148`). -/
  | ordered
  /-- Unordered CFG choice `X ::= τ₁ | ... | τ_p` (Figure 11, `main.tex:364`). -/
  | unordered
  deriving DecidableEq, Repr

/-- Rule definition for a nonterminal in a normalized PEGLL grammar. An empty alternate `[]`
represents the empty expression `ε` (Figure 4, `main.tex:167`). -/
@[ext]
structure RuleDef (T : Type u) (NT : Type v) : Type (max u v) where
  /-- Whether alternates are ordered (`/`) or unordered (`|`). -/
  kind : RuleKind
  /-- Sequence alternates `τ₁, ..., τ_p`. -/
  alts : List (List (Atom T NT))

/-- A normalized PEGLL grammar (`main.tex:143-174`, `351-386`) with start nonterminal `start`
and rule map `rules`. -/
@[ext]
structure PEGLLGrammar (T : Type u) (NT : Type v) : Type (max u v) where
  /-- Start nonterminal `S`. -/
  start : NT
  /-- Production map assigning each nonterminal a choice of atomic sequences. -/
  rules : NT → RuleDef T NT

/-- A grammar is a *pure PEG* if every nonterminal uses ordered choice (no unordered `|` rules). -/
def PEGLLGrammar.IsPurePEG {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) : Prop :=
  ∀ X : NT, (G.rules X).kind = .ordered

/-- Characterization of `PEGLLGrammar.IsPurePEG`. -/
theorem PEGLLGrammar.isPurePEG_iff {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) :
    G.IsPurePEG ↔ ∀ X : NT, (G.rules X).kind = .ordered :=
  Iff.rfl

/-- Predicate that an atom uses only CFG symbols (terminals and nonterminals, no lookahead). -/
def Atom.isCFG {T : Type u} {NT : Type v} : Atom T NT → Prop
  | .term _ => True
  | .nt _ => True
  | .andNt _ => False
  | .notNt _ => False

/-- A grammar is a *pure CFG* if every nonterminal uses unordered choice and no lookahead atoms. -/
def PEGLLGrammar.IsPureCFG {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) : Prop :=
  ∀ X : NT, (G.rules X).kind = .unordered ∧
    ∀ seq ∈ (G.rules X).alts, ∀ a ∈ seq, a.isCFG

/-- Characterization of `PEGLLGrammar.IsPureCFG`. -/
theorem PEGLLGrammar.isPureCFG_iff {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) :
    G.IsPureCFG ↔ ∀ X : NT, (G.rules X).kind = .unordered ∧
      ∀ seq ∈ (G.rules X).alts, ∀ a ∈ seq, a.isCFG :=
  Iff.rfl

/-- Mode tag on a grammar slot, implementing the `fail`/`pass` alternate duplication of
Figure 11 (`main.tex:357-386`) alongside standard ordered alternates (Figure 3). -/
inductive AltMode : Type
  /-- Standard slot for ordered-choice nonterminals (Figures 3-6). -/
  | std
  /-- Fail-mode duplicate `X_fail ::= α · β` for unordered choice (Figure 11). -/
  | uFail
  /-- Pass-mode duplicate `X_pass ::= α · β` for unordered choice (Figure 11). -/
  | uPass
  deriving Repr

/-- Computable `DecidableEq` on `AltMode`. -/
instance : DecidableEq AltMode := fun a b ↦
  match a, b with
  | .std, .std | .uFail, .uFail | .uPass, .uPass => isTrue rfl
  | .std, .uFail | .std, .uPass | .uFail, .std | .uFail, .uPass
  | .uPass, .std | .uPass, .uFail => isFalse (by intro h; cases h)

/-- Grammar slots used by PEGLL (`main.tex:109`, Figures 3, 4, 5, 6, 11). -/
inductive Slot (NT : Type v) : Type v
  /-- Slot `X_mode ::= x₁ ... x_{dot} · x_{dot+1} ... x_d` in alternate `altIdx`. -/
  | alt (nt : NT) (mode : AltMode) (altIdx : ℕ) (dot : ℕ)
  /-- Synthesized failure alternate `X ::= · ∅`
  (Figure 3 `main.tex:160`, Figure 11 `main.tex:382`). -/
  | failSlot (nt : NT)
  /-- Completed empty-alternate BSR marker `X ::= ε ·` (Figure 4 `main.tex:170`). -/
  | emptyDone (nt : NT) (mode : AltMode) (altIdx : ℕ)
  deriving Repr

/-- Computable `DecidableEq` on `Slot`. -/
instance {NT : Type v} [DecidableEq NT] : DecidableEq (Slot NT) := fun a b ↦
  match a, b with
  | .alt x₁ m₁ a₁ d₁, .alt x₂ m₂ a₂ d₂ =>
    if h : x₁ = x₂ ∧ m₁ = m₂ ∧ a₁ = a₂ ∧ d₁ = d₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .failSlot x₁, .failSlot x₂ =>
    if h : x₁ = x₂ then isTrue (h ▸ rfl)
    else isFalse (by intro he; cases he; exact h rfl)
  | .emptyDone x₁ m₁ a₁, .emptyDone x₂ m₂ a₂ =>
    if h : x₁ = x₂ ∧ m₁ = m₂ ∧ a₁ = a₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)
  | .alt .., .failSlot _ | .alt .., .emptyDone .. | .failSlot _, .alt ..
  | .failSlot _, .emptyDone .. | .emptyDone .., .alt .. | .emptyDone .., .failSlot _ =>
    isFalse (by intro h; cases h)

/-- Nonterminal head `X` of a grammar slot. -/
@[expose]
def Slot.head {NT : Type v} : Slot NT → NT
  | .alt X _ _ _ => X
  | .failSlot X => X
  | .emptyDone X _ _ => X

/-- Head of an alternate slot. -/
@[simp]
theorem Slot.head_alt {NT : Type v} (X : NT) (m : AltMode) (a d : ℕ) :
    (Slot.alt X m a d).head = X := by
  rw [Slot.head]

/-- Head of a failure slot. -/
@[simp]
theorem Slot.head_failSlot {NT : Type v} (X : NT) :
    (Slot.failSlot X).head = X := by
  rw [Slot.head]

/-- Head of an empty-done slot. -/
@[simp]
theorem Slot.head_emptyDone {NT : Type v} (X : NT) (m : AltMode) (a : ℕ) :
    (Slot.emptyDone X m a).head = X := by
  rw [Slot.head]

/-- Whether a slot is a valid grammar slot of `G`. -/
def Slot.IsValid {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) : Slot NT → Prop
  | .alt X mode altIdx dot =>
      (match (G.rules X).kind with
        | .ordered => mode = .std
        | .unordered => mode = .uFail ∨ mode = .uPass) ∧
      ∃ seq, (G.rules X).alts[altIdx]? = some seq ∧ dot ≤ seq.length
  | .failSlot _ => True
  | .emptyDone X mode altIdx =>
      (match (G.rules X).kind with
        | .ordered => mode = .std
        | .unordered => mode = .uFail ∨ mode = .uPass) ∧
      (G.rules X).alts[altIdx]? = some []

/-- Binary Subtree Representation (BSR) element `(L, i, j, k)` (`main.tex:109-112`). -/
@[ext]
structure BSRElem (NT : Type v) : Type v where
  /-- Grammar slot `X ::= α θ · β` (or `X ::= ε ·`). -/
  slot : Slot NT
  /-- Left extent `i` where `X` began matching. -/
  left : ℕ
  /-- Pivot index `j` where the symbol `θ` immediately before the dot began matching. -/
  pivot : ℕ
  /-- Right extent `k` where `θ` finished matching. -/
  right : ℕ
  deriving Repr

/-- Computable `DecidableEq` on `BSRElem`. -/
instance {NT : Type v} [DecidableEq NT] : DecidableEq (BSRElem NT) := fun a b ↦
  match a, b with
  | ⟨s₁, l₁, p₁, r₁⟩, ⟨s₂, l₂, p₂, r₂⟩ =>
    if h : s₁ = s₂ ∧ l₁ = l₂ ∧ p₁ = p₂ ∧ r₁ = r₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl⟩)

section BSRRelations

variable {T : Type u} {NT : Type v}

/-- Index ordering invariant `i ≤ j ≤ k` for BSR elements (`main.tex:109`). -/
def BSRElem.ValidBounds (e : BSRElem NT) : Prop :=
  e.left ≤ e.pivot ∧ e.pivot ≤ e.right

/-- Characterization of `BSRElem.ValidBounds`. -/
theorem BSRElem.validBounds_iff (e : BSRElem NT) :
    e.ValidBounds ↔ e.left ≤ e.pivot ∧ e.pivot ≤ e.right :=
  Iff.rfl

/-- A BSR element represents a *complete match* of its head nonterminal `X` when the dot sits
at the end of its alternate (`β = ε`, `main.tex:111`, `134`, `170`). -/
def BSRElem.IsComplete (G : PEGLLGrammar T NT) (e : BSRElem NT) : Prop :=
  match e.slot with
  | .emptyDone X _ altIdx => (G.rules X).alts[altIdx]? = some []
  | .alt X _ altIdx dot =>
      ∃ seq, (G.rules X).alts[altIdx]? = some seq ∧ 0 < seq.length ∧ dot = seq.length
  | .failSlot _ => False

/-- Failure slots are never complete BSR elements. -/
@[simp]
theorem BSRElem.isComplete_failSlot (G : PEGLLGrammar T NT) (X : NT) (i j k : ℕ) :
    BSRElem.IsComplete G ⟨.failSlot X, i, j, k⟩ ↔ False :=
  Iff.rfl

/-- Completeness characterization for empty-rule BSR elements. -/
theorem BSRElem.isComplete_emptyDone_iff (G : PEGLLGrammar T NT) (X : NT) (m : AltMode)
    (a i j k : ℕ) :
    BSRElem.IsComplete G ⟨.emptyDone X m a, i, j, k⟩ ↔ (G.rules X).alts[a]? = some [] :=
  Iff.rfl

/-- Completeness characterization for non-empty alternate BSR elements. -/
theorem BSRElem.isComplete_alt_iff (G : PEGLLGrammar T NT) (X : NT) (m : AltMode)
    (a d i j k : ℕ) :
    BSRElem.IsComplete G ⟨.alt X m a d, i, j, k⟩ ↔
      ∃ seq, (G.rules X).alts[a]? = some seq ∧ 0 < seq.length ∧ d = seq.length :=
  Iff.rfl

/-- Predecessor relation on BSR elements (`main.tex:112`):
`e₁ = (X ::= α · θ β, i, ℓ, j)` is a predecessor of `e₂ = (X ::= α θ · β, i, j, k)`. -/
def BSRElem.IsPredecessor (G : PEGLLGrammar T NT) (e₁ e₂ : BSRElem NT) : Prop :=
  match e₁.slot, e₂.slot with
  | .alt X₁ m₁ a₁ d₁, .alt X₂ m₂ a₂ d₂ =>
      X₁ = X₂ ∧ m₁ = m₂ ∧ a₁ = a₂ ∧ 0 < d₁ ∧ d₂ = d₁ + 1 ∧
      (∃ seq, (G.rules X₁).alts[a₁]? = some seq ∧ d₂ ≤ seq.length) ∧
      e₁.left = e₂.left ∧ e₁.right = e₂.pivot
  | _, _ => False

/-- Successor relation on BSR elements, dual to `IsPredecessor` (`main.tex:112`). -/
def BSRElem.IsSuccessor (G : PEGLLGrammar T NT) (e₂ e₁ : BSRElem NT) : Prop :=
  BSRElem.IsPredecessor G e₁ e₂

/-- Child relation on BSR elements (`main.tex:112`): when the symbol immediately before the dot in
`eParent = (X ::= α A · β, i, j, k)` is a nonterminal `A`, any complete BSR element
`eChild = (A ::= δ ·, j, m, k)` is a child of `eParent`. -/
def BSRElem.IsChild (G : PEGLLGrammar T NT) (eChild eParent : BSRElem NT) : Prop :=
  match eParent.slot with
  | .alt X _ a (d + 1) =>
      ∃ (seq : List (Atom T NT)) (A : NT),
        (G.rules X).alts[a]? = some seq ∧
        seq[d]? = some (.nt A) ∧
        eChild.slot.head = A ∧
        eChild.IsComplete G ∧
        eChild.left = eParent.pivot ∧
        eChild.right = eParent.right
  | _ => False

/-- Parent relation on BSR elements, dual to `IsChild` (`main.tex:112`). -/
def BSRElem.IsParent (G : PEGLLGrammar T NT) (eParent eChild : BSRElem NT) : Prop :=
  BSRElem.IsChild G eChild eParent

/-- Predecessor and successor are exact converses (`main.tex:112`). -/
theorem bsr_isSuccessor_iff_isPredecessor (G : PEGLLGrammar T NT) (e₁ e₂ : BSRElem NT) :
    BSRElem.IsSuccessor G e₂ e₁ ↔ BSRElem.IsPredecessor G e₁ e₂ :=
  Iff.rfl

/-- Parent and child are exact converses (`main.tex:112`). -/
theorem bsr_isParent_iff_isChild (G : PEGLLGrammar T NT) (eParent eChild : BSRElem NT) :
    BSRElem.IsParent G eParent eChild ↔ BSRElem.IsChild G eChild eParent :=
  Iff.rfl

end BSRRelations

/-! ### Derivation Trees and BSR Parse-Tree Reconstruction (`main.tex:109-113`) -/

mutual
  /-- Inductive derivation tree for a nonterminal `X` spanning input indices `[i, k)` of `s`. -/
  inductive ParseTree {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) (s : List T) :
      NT → ℕ → ℕ → Type (max u v)
    /-- Empty alternate match `X ::= ε ·` at position `i`. -/
    | empty (X : NT) (mode : AltMode) (altIdx : ℕ) (i : ℕ)
        (halt : (G.rules X).alts[altIdx]? = some []) (hi : i ≤ s.length) :
        ParseTree G s X i i
    /-- Nonempty alternate match `X ::= x₁ ... x_d ·` spanning `[i, k)`. -/
    | node (X : NT) (mode : AltMode) (altIdx : ℕ) (seq : List (Atom T NT))
        (halt : (G.rules X).alts[altIdx]? = some seq) (hne : 0 < seq.length)
        (i k : ℕ) (ch : SeqTree G s X mode altIdx seq seq.length i k) :
        ParseTree G s X i k

  /-- Inductive prefix derivation tree for the first `dot` atoms of sequence `seq` spanning
  `[i, k)`. -/
  inductive SeqTree {T : Type u} {NT : Type v} (G : PEGLLGrammar T NT) (s : List T) :
      NT → AltMode → ℕ → List (Atom T NT) → ℕ → ℕ → ℕ → Type (max u v)
    /-- Empty prefix (`dot = 0`) at starting position `i`. -/
    | nil {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
        (i : ℕ) (hi : i ≤ s.length) :
        SeqTree G s X mode altIdx seq 0 i i
    /-- Terminal atom `a` matching `s[j]? = some a`, advancing from `j` to `j + 1`. -/
    | snocTerm {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
        {dot i j : ℕ} {a : T}
        (prev : SeqTree G s X mode altIdx seq dot i j)
        (hat : seq[dot]? = some (.term a)) (hmatch : s[j]? = some a) :
        SeqTree G s X mode altIdx seq (dot + 1) i (j + 1)
    /-- Nonterminal atom `A` matching via child subtree `child` spanning `[j, k)`. -/
    | snocNt {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
        {dot i j k : ℕ} {A : NT}
        (prev : SeqTree G s X mode altIdx seq dot i j)
        (hat : seq[dot]? = some (.nt A))
        (child : ParseTree G s A j k) :
        SeqTree G s X mode altIdx seq (dot + 1) i k
    /-- Positive lookahead atom `&A` consuming no input at position `j`. -/
    | snocAnd {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
        {dot i j : ℕ} {A : NT}
        (prev : SeqTree G s X mode altIdx seq dot i j)
        (hat : seq[dot]? = some (.andNt A)) :
        SeqTree G s X mode altIdx seq (dot + 1) i j
    /-- Negative lookahead atom `!A` consuming no input at position `j`. -/
    | snocNot {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
        {dot i j : ℕ} {A : NT}
        (prev : SeqTree G s X mode altIdx seq dot i j)
        (hat : seq[dot]? = some (.notNt A)) :
        SeqTree G s X mode altIdx seq (dot + 1) i j
end

section ParseTreeBSR

variable {T : Type u} {NT : Type v} {G : PEGLLGrammar T NT} {s : List T}

mutual
  /-- Every `ParseTree` spanning `[i, k)` satisfies `i ≤ k ≤ s.length`. -/
  theorem ParseTree.bounds {X : NT} {i k : ℕ} :
      ParseTree G s X i k → i ≤ k ∧ k ≤ s.length
    | .empty _ _ _ i _ hi => ⟨Nat.le_refl i, hi⟩
    | .node _ _ _ _ _ _ _ _ ch => ch.bounds

  /-- Every `SeqTree` spanning `[i, k)` satisfies `i ≤ k ≤ s.length`. -/
  theorem SeqTree.bounds {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
      {dot i k : ℕ} : SeqTree G s X mode altIdx seq dot i k → i ≤ k ∧ k ≤ s.length
    | .nil i hi => ⟨Nat.le_refl i, hi⟩
    | .snocTerm (j := j) prev _ hmatch => by
      have hjlt : j < s.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hmatch
      exact ⟨Nat.le_succ_of_le prev.bounds.1, hjlt⟩
    | .snocNt prev _ child => ⟨prev.bounds.1.trans child.bounds.1, child.bounds.2⟩
    | .snocAnd prev _ => prev.bounds
    | .snocNot prev _ => prev.bounds
end

/-- Pivot index of the final atom in a nonempty `SeqTree`. -/
def SeqTree.lastPivot {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
    {dot i k : ℕ} : SeqTree G s X mode altIdx seq dot i k → ℕ
  | .nil i _ => i
  | .snocTerm (j := j) _ _ _ => j
  | .snocNt (j := j) _ _ _ => j
  | .snocAnd (j := j) _ _ => j
  | .snocNot (j := j) _ _ => j

/-- Topmost BSR element of a `SeqTree` with `dot > 0`. -/
def SeqTree.topBSR {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
    {dot i k : ℕ} (t : SeqTree G s X mode altIdx seq dot i k) : BSRElem NT :=
  ⟨.alt X mode altIdx dot, i, t.lastPivot, k⟩

/-- Root complete BSR element of a `ParseTree` (`main.tex:111`). -/
def ParseTree.rootBSR {X : NT} {i k : ℕ} : ParseTree G s X i k → BSRElem NT
  | .empty X mode altIdx i _ _ => ⟨.emptyDone X mode altIdx, i, i, i⟩
  | .node _ _ _ _ _ _ _ _ ch => ch.topBSR

mutual
  /-- Extracts the full list of BSR elements encoding a `ParseTree` (`main.tex:106-112`). -/
  def ParseTree.toBSR {X : NT} {i k : ℕ} : ParseTree G s X i k → List (BSRElem NT)
    | .empty X mode altIdx i _ _ => [⟨.emptyDone X mode altIdx, i, i, i⟩]
    | .node _ _ _ _ _ _ _ _ ch => ch.toBSR

  /-- Extracts the list of BSR elements encoding a `SeqTree`. -/
  def SeqTree.toBSR {X : NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T NT)}
      {dot i k : ℕ} : SeqTree G s X mode altIdx seq dot i k → List (BSRElem NT)
    | .nil _ _ => []
    | .snocTerm (dot := d) (i := i) (j := j) prev _ _ =>
        ⟨.alt X mode altIdx (d + 1), i, j, j + 1⟩ :: prev.toBSR
    | .snocNt (dot := d) (i := i) (j := j) (k := k) prev _ child =>
        ⟨.alt X mode altIdx (d + 1), i, j, k⟩ :: (prev.toBSR ++ child.toBSR)
    | .snocAnd (dot := d) (i := i) (j := j) prev _ =>
        ⟨.alt X mode altIdx (d + 1), i, j, j⟩ :: prev.toBSR
    | .snocNot (dot := d) (i := i) (j := j) prev _ =>
        ⟨.alt X mode altIdx (d + 1), i, j, j⟩ :: prev.toBSR
end

/-- The root BSR element of a `ParseTree` is complete, belongs to `t.toBSR`, and spans `[i, k)`
with head `X` (`main.tex:111`). -/
theorem ParseTree.rootBSR_spec {X : NT} {i k : ℕ} (t : ParseTree G s X i k) :
    t.rootBSR ∈ t.toBSR ∧
    t.rootBSR.IsComplete G ∧
    t.rootBSR.slot.head = X ∧
    t.rootBSR.left = i ∧
    t.rootBSR.right = k := by
  cases t with
  | empty X mode altIdx i halt _ =>
    exact ⟨List.mem_singleton_self _, halt, rfl, rfl, rfl⟩
  | node X mode altIdx seq halt hne i k ch =>
    have hch : ∀ {d} (c : SeqTree G s X mode altIdx seq d i k), d = seq.length →
        c.topBSR ∈ c.toBSR ∧ c.topBSR.IsComplete G ∧
        c.topBSR.slot.head = X ∧ c.topBSR.left = i ∧ c.topBSR.right = k := by
      intro d c hd
      cases c with
      | nil _ _ => omega
      | snocTerm _ _ _ =>
        exact ⟨List.mem_cons_self, ⟨seq, halt, hne, hd⟩, rfl, rfl, rfl⟩
      | snocNt _ _ _ =>
        exact ⟨List.mem_cons_self, ⟨seq, halt, hne, hd⟩, rfl, rfl, rfl⟩
      | snocAnd _ _ =>
        exact ⟨List.mem_cons_self, ⟨seq, halt, hne, hd⟩, rfl, rfl, rfl⟩
      | snocNot _ _ =>
        exact ⟨List.mem_cons_self, ⟨seq, halt, hne, hd⟩, rfl, rfl, rfl⟩
    exact hch ch rfl

mutual
  /-- Every BSR element extracted from a `ParseTree` satisfies `i ≤ j ≤ k ≤ s.length`
  (`main.tex:109`). -/
  theorem ParseTree.toBSR_validBounds {X : NT} {i k : ℕ} :
      (t : ParseTree G s X i k) → ∀ e ∈ t.toBSR, e.ValidBounds ∧ e.right ≤ s.length
    | .empty _ _ _ i _ hi, e, he => by
      rw [ParseTree.toBSR, List.mem_singleton] at he
      subst he
      exact ⟨⟨Nat.le_refl i, Nat.le_refl i⟩, hi⟩
    | .node _ _ _ _ _ _ _ _ ch, e, he => ch.toBSR_validBounds e he

  /-- Every BSR element extracted from a `SeqTree` satisfies `i ≤ j ≤ k ≤ s.length`. -/
  theorem SeqTree.toBSR_validBounds {X : NT} {mode : AltMode} {altIdx : ℕ}
      {seq : List (Atom T NT)} {dot i k : ℕ} :
      (t : SeqTree G s X mode altIdx seq dot i k) →
        ∀ e ∈ t.toBSR, e.ValidBounds ∧ e.right ≤ s.length
    | .nil _ _, _, he => by cases he
    | .snocTerm (j := j) prev _ hmatch, e, he => by
      rw [SeqTree.toBSR, List.mem_cons] at he
      rcases he with rfl | he'
      · have hjlt : j < s.length := by
          by_contra hge
          simp [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hmatch
        exact ⟨⟨prev.bounds.1, Nat.le_succ j⟩, hjlt⟩
      · exact prev.toBSR_validBounds e he'
    | .snocNt prev _ child, e, he => by
      rw [SeqTree.toBSR, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨⟨prev.bounds.1, child.bounds.1⟩, child.bounds.2⟩
      · rcases List.mem_append.mp he' with hp | hc
        · exact prev.toBSR_validBounds e hp
        · exact child.toBSR_validBounds e hc
    | .snocAnd prev _, e, he => by
      rw [SeqTree.toBSR, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨⟨prev.bounds.1, Nat.le_refl _⟩, prev.bounds.2⟩
      · exact prev.toBSR_validBounds e he'
    | .snocNot prev _, e, he => by
      rw [SeqTree.toBSR, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨⟨prev.bounds.1, Nat.le_refl _⟩, prev.bounds.2⟩
      · exact prev.toBSR_validBounds e he'
end

/-- Child linkage in BSR extraction (`main.tex:112`): for a nonterminal step `snocNt`, the child
tree's root BSR element is a genuine BSR child of the step's topmost BSR element. -/
theorem SeqTree.snocNt_rootBSR_isChild {X A : NT} {mode : AltMode} {altIdx d i j k : ℕ}
    {seq : List (Atom T NT)} (halt : (G.rules X).alts[altIdx]? = some seq)
    (prev : SeqTree G s X mode altIdx seq d i j)
    (hat : seq[d]? = some (.nt A)) (child : ParseTree G s A j k) :
    BSRElem.IsChild G child.rootBSR (SeqTree.snocNt prev hat child).topBSR := by
  rcases child.rootBSR_spec with ⟨_, hcomp, hhead, hleft, hright⟩
  exact ⟨seq, A, halt, hat, hhead, hcomp, hleft, hright⟩

/-- Predecessor linkage in BSR extraction (`main.tex:112`): for any step with `d > 0`, the
preceding prefix's topmost BSR element is a genuine BSR predecessor of the current step's topmost
BSR element. -/
theorem SeqTree.snocTerm_isPredecessor {X : NT} {mode : AltMode} {altIdx d i j : ℕ} {a : T}
    {seq : List (Atom T NT)} (halt : (G.rules X).alts[altIdx]? = some seq)
    (hd : 0 < d) (prev : SeqTree G s X mode altIdx seq d i j)
    (hat : seq[d]? = some (.term a)) (hmatch : s[j]? = some a) :
    BSRElem.IsPredecessor G prev.topBSR (SeqTree.snocTerm prev hat hmatch).topBSR := by
  have hdle : d + 1 ≤ seq.length := by
    by_contra hgt
    have hnone : seq[d]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hat; cases hat
  exact ⟨rfl, rfl, rfl, hd, rfl, ⟨seq, halt, hdle⟩, rfl, rfl⟩

/-- A BSR set `B` is *reconstructible* over `(G, s)` with height witness `rank : BSRElem NT → ℕ`
if every element in `B` obeys valid bounds, terminal matches agree with `s`, every non-initial
slot has a predecessor in `B` of strictly smaller rank, and every nonterminal slot has a complete
child in `B` of strictly smaller rank (`main.tex:112`). -/
structure BSRReconstructible (G : PEGLLGrammar T NT) (s : List T) (B : Set (BSRElem NT))
    (rank : BSRElem NT → ℕ) : Prop where
  /-- Every element has valid bounds inside `[0, s.length]`. -/
  bounds : ∀ e ∈ B, e.ValidBounds ∧ e.right ≤ s.length
  /-- Empty-rule BSR elements have `left = pivot = right`. -/
  empty_eq : ∀ {X mode a i j k},
    ⟨.emptyDone X mode a, i, j, k⟩ ∈ B → i = k
  /-- Nonempty slot elements reference a valid sequence and position. -/
  alt_valid : ∀ {X mode a d i j k},
    ⟨.alt X mode a d, i, j, k⟩ ∈ B →
      ∃ seq, (G.rules X).alts[a]? = some seq ∧ 0 < d ∧ d ≤ seq.length
  /-- First atom (`dot = 1`) starts at `left = pivot`. -/
  first_pivot : ∀ {X mode a i j k},
    ⟨.alt X mode a 1, i, j, k⟩ ∈ B → i = j
  /-- Predecessor closure (`dot > 1`): every non-initial BSR element has a predecessor in `B`
  with strictly smaller rank (`main.tex:112`). -/
  pred_closed : ∀ {X mode a d i j k},
    0 < d → ⟨.alt X mode a (d + 1), i, j, k⟩ ∈ B →
      ∃ e₁ ∈ B, BSRElem.IsPredecessor G e₁ ⟨.alt X mode a (d + 1), i, j, k⟩ ∧
        rank e₁ < rank ⟨.alt X mode a (d + 1), i, j, k⟩
  /-- Terminal atom soundness: when the atom before the dot is `term t`, `s[j]? = some t` and
  `k = j + 1`. -/
  term_sound : ∀ {X mode a d i j k seq t},
    ⟨.alt X mode a (d + 1), i, j, k⟩ ∈ B →
      (G.rules X).alts[a]? = some seq → seq[d]? = some (.term t) →
      s[j]? = some t ∧ k = j + 1
  /-- Child closure (`main.tex:112`): when the atom before the dot is `nt A`, there is a complete
  child BSR element for `A` in `B` with strictly smaller rank. -/
  child_closed : ∀ {X mode a d i j k seq A},
    ⟨.alt X mode a (d + 1), i, j, k⟩ ∈ B →
      (G.rules X).alts[a]? = some seq → seq[d]? = some (.nt A) →
      ∃ eC ∈ B, BSRElem.IsChild G eC ⟨.alt X mode a (d + 1), i, j, k⟩ ∧
        rank eC < rank ⟨.alt X mode a (d + 1), i, j, k⟩
  /-- Lookahead atoms consume no input (`j = k`). -/
  lookahead_eq : ∀ {X mode a d i j k seq A},
    ⟨.alt X mode a (d + 1), i, j, k⟩ ∈ B →
      (G.rules X).alts[a]? = some seq →
      (seq[d]? = some (.andNt A) ∨ seq[d]? = some (.notNt A)) →
      j = k

/-- Parse-tree reconstruction from a BSR set (`main.tex:112`): every complete BSR element in a
reconstructible BSR set `B` reconstructs a genuine `ParseTree` spanning `[e.left, e.right)`. -/
theorem ParseTree.reconstruct_of_bsrClosed {B : Set (BSRElem NT)} {rank : BSRElem NT → ℕ}
    (hB : BSRReconstructible G s B rank) :
    ∀ e ∈ B, e.IsComplete G → Nonempty (ParseTree G s e.slot.head e.left e.right) := by
  have hmain : ∀ n (e : BSRElem NT), rank e ≤ n → e ∈ B →
      (e.IsComplete G → Nonempty (ParseTree G s e.slot.head e.left e.right)) ∧
      (∀ X mode a d seq, e.slot = .alt X mode a d → (G.rules X).alts[a]? = some seq →
        Nonempty (SeqTree G s X mode a seq d e.left e.right)) := by
    intro n
    induction n with
    | zero =>
      intro e hr he
      constructor
      · intro hcomp
        cases hs : e.slot with
        | failSlot X => simp [BSRElem.IsComplete, hs] at hcomp
        | emptyDone X mode a =>
          rcases e with ⟨slot, i, j, k⟩
          dsimp at hs; subst hs
          have hik : i = k := hB.empty_eq he
          subst hik
          have hhi : i ≤ s.length := (hB.bounds _ he).2
          exact ⟨.empty X mode a i hcomp hhi⟩
        | alt X mode a d =>
          rcases e with ⟨slot, i, j, k⟩
          dsimp at hs; subst hs
          rcases hcomp with ⟨seq, halt, hne, rfl⟩
          have hseq : Nonempty (SeqTree G s X mode a seq seq.length i k) := by
            cases hd : seq.length with
            | zero => omega
            | succ d' =>
              cases d' with
              | zero =>
                have hij : i = j := hB.first_pivot (hd ▸ he)
                subst hij
                have hi : i ≤ s.length :=
                  (hB.bounds _ (hd ▸ he)).1.1.trans
                    ((hB.bounds _ (hd ▸ he)).1.2.trans (hB.bounds _ (hd ▸ he)).2)
                have hat0 : ∃ at0, seq[0]? = some at0 := by
                  cases seq with
                  | nil => simp at hd
                  | cons hd0 _ => exact ⟨hd0, rfl⟩
                rcases hat0 with ⟨at0, hat0⟩
                cases at0 with
                | term t =>
                  rcases hB.term_sound (hd ▸ he) halt hat0 with ⟨hm, rfl⟩
                  exact ⟨.snocTerm (.nil i hi) hat0 hm⟩
                | nt A =>
                  rcases hB.child_closed (hd ▸ he) halt hat0 with ⟨eC, _, _, hlt⟩
                  have hr' : rank ⟨.alt X mode a (0 + 1), i, i, k⟩ ≤ 0 := by
                    simpa [hd] using hr
                  omega
                | andNt A =>
                  have hjk := hB.lookahead_eq (hd ▸ he) halt (Or.inl hat0)
                  subst hjk
                  exact ⟨.snocAnd (.nil i hi) hat0⟩
                | notNt A =>
                  have hjk := hB.lookahead_eq (hd ▸ he) halt (Or.inr hat0)
                  subst hjk
                  exact ⟨.snocNot (.nil i hi) hat0⟩
              | succ d'' =>
                rcases hB.pred_closed (Nat.succ_pos d'') (hd ▸ he) with ⟨e₁, _, _, hlt⟩
                have hr' : rank ⟨.alt X mode a (d''.succ + 1), i, j, k⟩ ≤ 0 := by
                  simpa [hd] using hr
                omega
          rcases hseq with ⟨ch⟩
          exact ⟨.node X mode a seq halt hne i k ch⟩
      · intro X mode a d seq hs halt
        rcases e with ⟨slot, i, j, k⟩
        dsimp at hs; subst hs
        rcases hB.alt_valid he with ⟨seq', halt', hdpos, _⟩
        rw [halt] at halt'; cases halt'
        cases d with
        | zero => omega
        | succ d' =>
          cases d' with
          | zero =>
            have hij : i = j := hB.first_pivot he
            subst hij
            have hi : i ≤ s.length :=
              (hB.bounds _ he).1.1.trans ((hB.bounds _ he).1.2.trans (hB.bounds _ he).2)
            have hat0 : ∃ at0, seq[0]? = some at0 := by
              have hlt0 : 0 < seq.length := by
                rcases hB.alt_valid he with ⟨seq'', halt'', _, hle⟩
                rw [halt] at halt''; cases halt''; omega
              exact ⟨seq[0]'hlt0, List.getElem?_eq_getElem hlt0⟩
            rcases hat0 with ⟨at0, hat0⟩
            cases at0 with
            | term t =>
              rcases hB.term_sound he halt hat0 with ⟨hm, rfl⟩
              exact ⟨.snocTerm (.nil i hi) hat0 hm⟩
            | nt A =>
              rcases hB.child_closed he halt hat0 with ⟨eC, _, _, hlt⟩
              omega
            | andNt A =>
              have hjk := hB.lookahead_eq he halt (Or.inl hat0)
              subst hjk
              exact ⟨.snocAnd (.nil i hi) hat0⟩
            | notNt A =>
              have hjk := hB.lookahead_eq he halt (Or.inr hat0)
              subst hjk
              exact ⟨.snocNot (.nil i hi) hat0⟩
          | succ d'' =>
            rcases hB.pred_closed (Nat.succ_pos d'') he with ⟨e₁, _, _, hlt⟩
            have hr' : rank ⟨.alt X mode a (d''.succ + 1), i, j, k⟩ ≤ 0 := by
              simpa [Nat.succ_eq_add_one] using hr
            omega
    | succ n ih =>
      intro e hr he
      have hseqStep : ∀ X mode a d seq, e.slot = .alt X mode a d →
          (G.rules X).alts[a]? = some seq →
          Nonempty (SeqTree G s X mode a seq d e.left e.right) := by
        intro X mode a d seq hs halt
        rcases e with ⟨slot, i, j, k⟩
        dsimp at hs; subst hs
        rcases hB.alt_valid he with ⟨seq', halt', hdpos, hdle⟩
        rw [halt] at halt'; cases halt'
        cases d with
        | zero => omega
        | succ d' =>
          have hprev : Nonempty (SeqTree G s X mode a seq d' i j) := by
            cases d' with
            | zero =>
              have hij : i = j := hB.first_pivot he
              subst hij
              have hi : i ≤ s.length :=
                (hB.bounds _ he).1.1.trans ((hB.bounds _ he).1.2.trans (hB.bounds _ he).2)
              exact ⟨.nil i hi⟩
            | succ d'' =>
              rcases hB.pred_closed (Nat.succ_pos d'') he with ⟨e₁, he₁, hpred, hlt⟩
              cases hs₁ : e₁.slot with
              | failSlot _ => simp [BSRElem.IsPredecessor, hs₁] at hpred
              | emptyDone _ _ _ => simp [BSRElem.IsPredecessor, hs₁] at hpred
              | alt X₁ m₁ a₁ d₁ =>
                simp only [BSRElem.IsPredecessor, hs₁] at hpred
                rcases hpred with ⟨rfl, rfl, rfl, _, hd1, _, hleft, hright⟩
                have hd1eq : d₁ = d'' + 1 := by omega
                subst hd1eq
                have hlt' : rank e₁ < rank ⟨.alt X₁ m₁ a₁ (d'' + 1 + 1), i, j, k⟩ := by
                  simpa [Nat.succ_eq_add_one] using hlt
                have hseq1 := (ih e₁ (by omega) he₁).2 X₁ m₁ a₁ (d'' + 1) seq hs₁ halt
                rw [hleft, hright] at hseq1
                exact hseq1
          rcases hprev with ⟨prev⟩
          have hdlt : d' < seq.length := by omega
          have hat : seq[d']? = some (seq[d']'hdlt) := List.getElem?_eq_getElem hdlt
          cases hsym : seq[d']'hdlt with
          | term t =>
            rw [hsym] at hat
            rcases hB.term_sound he halt hat with ⟨hm, rfl⟩
            exact ⟨.snocTerm prev hat hm⟩
          | nt A =>
            rw [hsym] at hat
            rcases hB.child_closed he halt hat with ⟨eC, heC, hchild, hlt⟩
            simp only [BSRElem.IsChild] at hchild
            rcases hchild with ⟨seqC, AC, haltC, hatC, hheadC, hcompC, hleftC, hrightC⟩
            rw [halt] at haltC; cases haltC
            rw [hat] at hatC; cases hatC
            have htree := (ih eC (by omega) heC).1 hcompC
            rw [hheadC, hleftC, hrightC] at htree
            rcases htree with ⟨child⟩
            exact ⟨.snocNt prev hat child⟩
          | andNt A =>
            rw [hsym] at hat
            have hjk := hB.lookahead_eq he halt (Or.inl hat)
            subst hjk
            exact ⟨.snocAnd prev hat⟩
          | notNt A =>
            rw [hsym] at hat
            have hjk := hB.lookahead_eq he halt (Or.inr hat)
            subst hjk
            exact ⟨.snocNot prev hat⟩
      refine ⟨?_, hseqStep⟩
      intro hcomp
      cases hs : e.slot with
      | failSlot _ => simp [BSRElem.IsComplete, hs] at hcomp
      | emptyDone X mode a =>
        rcases e with ⟨slot, i, j, k⟩
        dsimp at hs; subst hs
        have hik : i = k := hB.empty_eq he
        subst hik
        exact ⟨.empty X mode a i hcomp (hB.bounds _ he).2⟩
      | alt X mode a d =>
        rcases e with ⟨slot, i, j, k⟩
        dsimp at hs; subst hs
        rcases hcomp with ⟨seq, halt, hne, rfl⟩
        rcases hseqStep X mode a seq.length seq rfl halt with ⟨ch⟩
        exact ⟨.node X mode a seq halt hne i k ch⟩
  intro e he hcomp
  exact (hmain (rank e) e (Nat.le_refl _) he).1 hcomp

end ParseTreeBSR

/-! ### Canonical Embeddings to `PEG` and from Mathlib's `ContextFreeGrammar` -/

section Embeddings

variable {T : Type u} {NT : Type v}

/-- Translates a normalized atom into a core `PExpr`. -/
def Atom.toPExpr : Atom T NT → PExpr T NT
  | .term a => .lit [a]
  | .nt Y => .nt Y
  | .andNt Y => .andPred (.nt Y)
  | .notNt Y => .notPred (.nt Y)

/-- `Atom.toPExpr` on a terminal. -/
@[simp]
theorem Atom.toPExpr_term (a : T) : (Atom.term a : Atom T NT).toPExpr = .lit [a] := by
  rw [Atom.toPExpr]

/-- `Atom.toPExpr` on a nonterminal. -/
@[simp]
theorem Atom.toPExpr_nt (Y : NT) : (Atom.nt Y : Atom T NT).toPExpr = .nt Y := by
  rw [Atom.toPExpr]

/-- `Atom.toPExpr` on a positive lookahead. -/
@[simp]
theorem Atom.toPExpr_andNt (Y : NT) : (Atom.andNt Y : Atom T NT).toPExpr = .andPred (.nt Y) := by
  rw [Atom.toPExpr]

/-- `Atom.toPExpr` on a negative lookahead. -/
@[simp]
theorem Atom.toPExpr_notNt (Y : NT) : (Atom.notNt Y : Atom T NT).toPExpr = .notPred (.nt Y) := by
  rw [Atom.toPExpr]

/-- Translates a sequence of atoms into a right-nested core `PExpr.seq` (ending in `.eps`). -/
def seqToPExpr : List (Atom T NT) → PExpr T NT
  | [] => .eps
  | a :: as => .seq a.toPExpr (seqToPExpr as)

/-- `seqToPExpr` on the empty list. -/
@[simp]
theorem seqToPExpr_nil : seqToPExpr ([] : List (Atom T NT)) = .eps := by
  rw [seqToPExpr]

/-- `seqToPExpr` on a cons list. -/
@[simp]
theorem seqToPExpr_cons (a : Atom T NT) (as : List (Atom T NT)) :
    seqToPExpr (a :: as) = .seq a.toPExpr (seqToPExpr as) := by
  rw [seqToPExpr]

/-- Translates a list of alternates into a right-nested core `PExpr.ordChoice` (ending in
`.fail`). -/
def altsToPExpr : List (List (Atom T NT)) → PExpr T NT
  | [] => .fail
  | alt :: alts => .ordChoice (seqToPExpr alt) (altsToPExpr alts)

/-- `altsToPExpr` on the empty list. -/
@[simp]
theorem altsToPExpr_nil : altsToPExpr ([] : List (List (Atom T NT))) = .fail := by
  rw [altsToPExpr]

/-- `altsToPExpr` on a cons list. -/
@[simp]
theorem altsToPExpr_cons (alt : List (Atom T NT)) (alts : List (List (Atom T NT))) :
    altsToPExpr (alt :: alts) = .ordChoice (seqToPExpr alt) (altsToPExpr alts) := by
  rw [altsToPExpr]

/-- Canonical translation of a normalized `PEGLLGrammar` into a core `PEG` (for pure PEG
rules). -/
def PEGLLGrammar.toPEG (G : PEGLLGrammar T NT) : PEG T NT where
  rule X := altsToPExpr (G.rules X).alts
  start := G.start

/-- Rule projection of `PEGLLGrammar.toPEG`. -/
@[simp]
theorem PEGLLGrammar.toPEG_rule (G : PEGLLGrammar T NT) (X : NT) :
    G.toPEG.rule X = altsToPExpr (G.rules X).alts := by
  rw [PEGLLGrammar.toPEG]

/-- Start symbol projection of `PEGLLGrammar.toPEG`. -/
@[simp]
theorem PEGLLGrammar.toPEG_start (G : PEGLLGrammar T NT) :
    G.toPEG.start = G.start := by
  rw [PEGLLGrammar.toPEG]

/-- Translates a Mathlib `Symbol T N` into a PEGLL `Atom T N`. -/
@[expose]
def symbolToAtom {N : Type v} : Symbol T N → Atom T N
  | .terminal t => .term t
  | .nonterminal n => .nt n

/-- Equation lemma for `symbolToAtom` on a terminal symbol. -/
@[simp]
theorem symbolToAtom_terminal {N : Type v} (t : T) :
    symbolToAtom (Symbol.terminal t : Symbol T N) = .term t := rfl

/-- Equation lemma for `symbolToAtom` on a nonterminal symbol. -/
@[simp]
theorem symbolToAtom_nonterminal {N : Type v} (n : N) :
    symbolToAtom (Symbol.nonterminal n : Symbol T N) = .nt n := rfl

/-- Translates a Mathlib `ContextFreeGrammar T` (given an explicit enumeration `ruleList` of
`cfg.rules`) into a pure-CFG unordered-choice `PEGLLGrammar T cfg.NT`. -/
@[expose]
def ofCFGRules (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) : PEGLLGrammar T cfg.NT where
  start := cfg.initial
  rules X :=
    { kind := .unordered
      alts := (ruleList.filter (fun r ↦ decide (r.input = X))).map
        (fun r ↦ r.output.map symbolToAtom) }

/-- Start symbol of `ofCFGRules`. -/
@[simp]
theorem ofCFGRules_start (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) :
    (ofCFGRules cfg ruleList).start = cfg.initial := rfl

/-- Every rule of `ofCFGRules` has unordered choice kind. -/
@[simp]
theorem ofCFGRules_rules_kind (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) (X : cfg.NT) :
    ((ofCFGRules cfg ruleList).rules X).kind = .unordered := rfl

/-- Provenance of an alternate in `ofCFGRules`: every alternate `seq` at index `a` comes from a
rule `r ∈ ruleList` with `r.input = X` and `seq = r.output.map symbolToAtom`. -/
theorem ofCFGRules_alt_mem_rule (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)} {X : cfg.NT} {a : ℕ}
    {seq : List (Atom T cfg.NT)}
    (h : ((ofCFGRules cfg ruleList).rules X).alts[a]? = some seq) :
    ∃ r ∈ ruleList, r.input = X ∧ seq = r.output.map symbolToAtom := by
  have hmem : seq ∈ ((ofCFGRules cfg ruleList).rules X).alts := List.mem_of_getElem? h
  simp only [ofCFGRules, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  rcases hmem with ⟨r, ⟨hr, hx⟩, rfl⟩
  exact ⟨r, hr, hx, rfl⟩

/-- `ofCFGRules` always produces a pure CFG (`kind = .unordered`, no lookahead atoms). -/
theorem ofCFGRules_isPureCFG (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    (ruleList : List (ContextFreeRule T cfg.NT)) :
    (ofCFGRules cfg ruleList).IsPureCFG := by
  intro X
  refine ⟨rfl, ?_⟩
  intro seq hseq a ha
  simp only [ofCFGRules, List.mem_map, List.mem_filter] at hseq
  rcases hseq with ⟨r, _, rfl⟩
  rw [List.mem_map] at ha
  rcases ha with ⟨sym, _, rfl⟩
  cases sym <;> trivial

mutual
  /-- Every `ParseTree` of `ofCFGRules cfg ruleList` corresponds to a valid Mathlib
  `ContextFreeGrammar.Derives` derivation of `listSlice s i k`. -/
  theorem ofCFGRules_derives_of_parseTree (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
      {ruleList : List (ContextFreeRule T cfg.NT)}
      (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
      {s : List T} {X : cfg.NT} {i k : ℕ} :
      ParseTree (ofCFGRules cfg ruleList) s X i k →
      cfg.Derives [.nonterminal X] ((listSlice s i k).map .terminal)
    | .empty X _ _ i halt _ => by
      rw [listSlice_self, List.map_nil]
      have hmem : [] ∈ ((ofCFGRules cfg ruleList).rules X).alts :=
        List.mem_of_getElem? halt
      simp only [ofCFGRules, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      rcases hmem with ⟨r, ⟨hr, rfl⟩, hmap⟩
      have hout : r.output = [] := List.map_eq_nil_iff.mp hmap
      have hprod : cfg.Produces [.nonterminal r.input] [] := by
        refine ⟨r, (hrl r).mp hr, ?_⟩
        conv_rhs => rw [← hout]
        exact ContextFreeRule.Rewrites.input_output
      exact hprod.single
    | .node X _ _ seq halt _ i k ch => by
      have hmem : seq ∈ ((ofCFGRules cfg ruleList).rules X).alts :=
        List.mem_of_getElem? halt
      simp only [ofCFGRules, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      rcases hmem with ⟨r, ⟨hr, hx⟩, hseq⟩
      have hprod : cfg.Produces [.nonterminal X] r.output := by
        rw [← hx]
        exact ⟨r, (hrl r).mp hr, ContextFreeRule.Rewrites.input_output⟩
      have hder := ofCFGRules_derives_of_seqTree hrl ch r.output hseq.symm
      rw [← hseq, List.length_map, List.take_length] at hder
      exact hprod.trans_derives hder

  /-- Helper relating `SeqTree` prefixes to Mathlib `ContextFreeGrammar.Derives`. -/
  private theorem ofCFGRules_derives_of_seqTree {cfg : ContextFreeGrammar T} [DecidableEq cfg.NT]
      {ruleList : List (ContextFreeRule T cfg.NT)}
      (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
      {s : List T} {X : cfg.NT} {mode : AltMode} {altIdx : ℕ} {seq : List (Atom T cfg.NT)}
      {dot i k : ℕ} :
      SeqTree (ofCFGRules cfg ruleList) s X mode altIdx seq dot i k →
      ∀ (syms : List (Symbol T cfg.NT)),
        seq = syms.map symbolToAtom →
        cfg.Derives (syms.take dot) ((listSlice s i k).map .terminal)
    | .nil _ _, _, _ => by
      rw [List.take_zero, listSlice_self, List.map_nil]
    | .snocTerm (dot := d) (i := i) (j := j) (a := a) prev hat hmatch, syms, hseq => by
      rw [hseq] at hat
      have hdlt : d < syms.length := by
        by_contra hge
        have hnone : (syms.map symbolToAtom)[d]? = none := by
          rw [List.getElem?_eq_none]; simp; omega
        rw [hnone] at hat; cases hat
      have hsym : syms[d]'hdlt = .terminal a := by
        have h1 : (syms.map symbolToAtom)[d]? = some (symbolToAtom (syms[d]'hdlt)) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hdlt]; rfl
        rw [h1] at hat
        cases h2 : syms[d]'hdlt with
        | terminal t =>
          rw [h2] at hat
          simp only [symbolToAtom, Option.some.injEq, Atom.term.injEq] at hat
          rw [hat]
        | nonterminal n => rw [h2] at hat; simp [symbolToAtom] at hat
      have htake : syms.take (d + 1) = syms.take d ++ [.terminal a] := by
        rw [List.take_succ_eq_append_getElem hdlt, hsym]
      rw [htake, listSlice_append s prev.bounds.1 (Nat.le_succ j), listSlice_step hmatch,
        List.map_append, List.map_singleton]
      exact (ofCFGRules_derives_of_seqTree hrl prev syms hseq).append_right [.terminal a]
    | .snocNt (dot := d) (i := i) (j := j) (k := k) (A := A) prev hat child, syms, hseq => by
      rw [hseq] at hat
      have hdlt : d < syms.length := by
        by_contra hge
        have hnone : (syms.map symbolToAtom)[d]? = none := by
          rw [List.getElem?_eq_none]; simp; omega
        rw [hnone] at hat; cases hat
      have hsym : syms[d]'hdlt = .nonterminal A := by
        have h1 : (syms.map symbolToAtom)[d]? = some (symbolToAtom (syms[d]'hdlt)) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hdlt]; rfl
        rw [h1] at hat
        cases h2 : syms[d]'hdlt with
        | terminal t => rw [h2] at hat; simp [symbolToAtom] at hat
        | nonterminal n =>
          rw [h2] at hat
          simp only [symbolToAtom, Option.some.injEq, Atom.nt.injEq] at hat
          rw [hat]
      have htake : syms.take (d + 1) = syms.take d ++ [.nonterminal A] := by
        rw [List.take_succ_eq_append_getElem hdlt, hsym]
      rw [htake, listSlice_append s prev.bounds.1 child.bounds.1, List.map_append]
      have h1 := (ofCFGRules_derives_of_seqTree hrl prev syms hseq).append_right [.nonterminal A]
      have h2 := (ofCFGRules_derives_of_parseTree cfg hrl child).append_left
        ((listSlice s i j).map .terminal)
      exact h1.trans h2
    | .snocAnd (A := A) _ hat, syms, hseq => by
      rw [hseq] at hat
      have hmem : Atom.andNt A ∈ syms.map symbolToAtom := List.mem_of_getElem? hat
      rw [List.mem_map] at hmem
      rcases hmem with ⟨sym, _, hsym⟩
      cases sym <;> simp [symbolToAtom] at hsym
    | .snocNot (A := A) _ hat, syms, hseq => by
      rw [hseq] at hat
      have hmem : Atom.notNt A ∈ syms.map symbolToAtom := List.mem_of_getElem? hat
      rw [List.mem_map] at hmem
      rcases hmem with ⟨sym, _, hsym⟩
      cases sym <;> simp [symbolToAtom] at hsym
end

/-- `n`-step derivation relation for a Mathlib `ContextFreeGrammar`. -/
private inductive ProducesN {T : Type u} (cfg : ContextFreeGrammar T) :
    ℕ → List (Symbol T cfg.NT) → List (Symbol T cfg.NT) → Prop
  | zero (u : List (Symbol T cfg.NT)) : ProducesN cfg 0 u u
  | succ {n : ℕ} {u v w : List (Symbol T cfg.NT)}
      (h₁ : cfg.Produces u v) (h₂ : ProducesN cfg n v w) : ProducesN cfg (n + 1) u w

private theorem derives_of_producesN {cfg : ContextFreeGrammar T} {n : ℕ}
    {u w : List (Symbol T cfg.NT)} (h : ProducesN cfg n u w) : cfg.Derives u w := by
  induction h with
  | zero _ => exact ContextFreeGrammar.Derives.refl _
  | succ h₁ _ ih => exact h₁.trans_derives ih

private theorem exists_producesN_of_derives {cfg : ContextFreeGrammar T}
    {u w : List (Symbol T cfg.NT)} (h : cfg.Derives u w) : ∃ n, ProducesN cfg n u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | head h₁ _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .succ h₁ hn⟩

/-- Completeness of `ParseTree` for Mathlib's `ContextFreeGrammar`: every derivation
`cfg.Derives [.nonterminal X] ((listSlice s i k).map .terminal)` yields a genuine `ParseTree`
in `ofCFGRules cfg ruleList`. -/
theorem ofCFGRules_parseTree_of_derives (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)}
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {X : cfg.NT} {i k : ℕ}
    (hik : i ≤ k) (hks : k ≤ s.length)
    (h : cfg.Derives [.nonterminal X] ((listSlice s i k).map .terminal)) :
    Nonempty (ParseTree (ofCFGRules cfg ruleList) s X i k) := by
  have hsplit : ∀ (m₀ : ℕ) (a b : List (Symbol T cfg.NT)) (w : List T),
      ProducesN cfg m₀ (a ++ b) (w.map .terminal) →
      ∃ m₁ m₂ w₁ w₂, m₁ + m₂ = m₀ ∧ w = w₁ ++ w₂ ∧
        ProducesN cfg m₁ a (w₁.map .terminal) ∧
        ProducesN cfg m₂ b (w₂.map .terminal) := by
    intro m₀
    induction m₀ with
    | zero =>
      intro a b w hp0
      generalize hu : a ++ b = u at hp0
      generalize hv : w.map Symbol.terminal = v at hp0
      cases hp0 with
      | zero =>
        have hEq : a ++ b = w.map Symbol.terminal := hu.trans hv.symm
        refine ⟨0, 0, w.take a.length, w.drop a.length, rfl,
          (List.take_append_drop a.length w).symm, ?_, ?_⟩
        · have h1 := congrArg (List.take a.length) hEq
          rw [List.take_left, ← List.map_take] at h1
          exact h1 ▸ .zero _
        · have h2 := congrArg (List.drop a.length) hEq
          rw [List.drop_left, ← List.map_drop] at h2
          exact h2 ▸ .zero _
    | succ m₀ ihm =>
      intro a b w hps
      cases hps with
      | succ hprod hrest =>
        rcases hprod with ⟨r, hr, hrew⟩
        rcases (ContextFreeRule.rewrites_iff).mp hrew with ⟨p, q, hab, rfl⟩
        by_cases hpa : p.length < a.length
        · have hp_pref : p = a.take p.length := by
            have := congrArg (List.take p.length) hab
            rw [List.take_append_of_le_length (Nat.le_of_lt hpa),
              List.append_assoc, List.take_left] at this
            exact this.symm
          have hdrop_a : a.drop p.length = .nonterminal r.input :: a.drop (p.length + 1) := by
            have ha_get : a[p.length]? = some (.nonterminal r.input) := by
              have := congrArg (fun l ↦ l[p.length]?) hab
              rw [List.getElem?_append_left hpa, List.append_assoc,
                List.getElem?_append_right (Nat.le_refl _)] at this
              simpa using this
            have ha_el : a[p.length]'hpa = .nonterminal r.input := by
              simpa [List.getElem?_eq_getElem hpa] using ha_get
            rw [List.drop_eq_getElem_cons hpa, ha_el]
          have ha_eq : a = p ++ [.nonterminal r.input] ++ a.drop (p.length + 1) := by
            calc a = a.take p.length ++ a.drop p.length :=
                  (List.take_append_drop p.length a).symm
              _ = p ++ ([.nonterminal r.input] ++ a.drop (p.length + 1)) := by
                  rw [← hp_pref, hdrop_a]; rfl
              _ = p ++ [.nonterminal r.input] ++ a.drop (p.length + 1) := by
                  rw [List.append_assoc]
          have hq_eq : q = a.drop (p.length + 1) ++ b := by
            have h1 := hab
            rw [ha_eq, List.append_assoc, List.append_assoc, List.append_assoc] at h1
            exact (List.append_cancel_left (List.append_cancel_left h1)).symm
          have hmid : p ++ r.output ++ q = (p ++ r.output ++ a.drop (p.length + 1)) ++ b := by
            rw [hq_eq]
            simp only [List.append_assoc]
          rw [hmid] at hrest
          rcases ihm _ _ w hrest with ⟨m₁, m₂, w₁, w₂, hsum, hw, hp1, hp2⟩
          refine ⟨m₁ + 1, m₂, w₁, w₂, by omega, hw, ?_, hp2⟩
          refine .succ ⟨r, hr, ?_⟩ hp1
          conv_lhs => rw [ha_eq]
          exact ContextFreeRule.rewrites_of_exists_parts r p (a.drop (p.length + 1))
        · have hap : a.length ≤ p.length := Nat.not_lt.mp hpa
          have ha_eq : a = p.take a.length := by
            have := congrArg (List.take a.length) hab
            rwa [List.take_left, List.append_assoc,
              List.take_append_of_le_length hap] at this
          have hb_eq : b = p.drop a.length ++ [.nonterminal r.input] ++ q := by
            have := congrArg (List.drop a.length) hab
            rwa [List.drop_left, List.append_assoc, List.drop_append_of_le_length hap,
              ← List.append_assoc] at this
          have hp_eq : p = a ++ p.drop a.length := by
            calc p = p.take a.length ++ p.drop a.length := (List.take_append_drop a.length p).symm
              _ = a ++ p.drop a.length := by rw [← ha_eq]
          have hmid : p ++ r.output ++ q = a ++ (p.drop a.length ++ r.output ++ q) := by
            calc p ++ r.output ++ q = (a ++ p.drop a.length) ++ r.output ++ q := by rw [← hp_eq]
              _ = a ++ (p.drop a.length ++ r.output ++ q) := by
                simp only [List.append_assoc]
          rw [hmid] at hrest
          rcases ihm _ _ w hrest with ⟨m₁, m₂, w₁, w₂, hsum, hw, hp1, hp2⟩
          refine ⟨m₁, m₂ + 1, w₁, w₂, by omega, hw, hp1, ?_⟩
          refine .succ ⟨r, hr, ?_⟩ hp2
          rw [hb_eq]
          exact ContextFreeRule.rewrites_of_exists_parts r (p.drop a.length) q
  have hseq : ∀ (X : cfg.NT) (altIdx : ℕ) (syms : List (Symbol T cfg.NT))
      (dot i k m : ℕ),
      i ≤ k → k ≤ s.length → dot ≤ syms.length →
      ProducesN cfg m (syms.take dot) ((listSlice s i k).map .terminal) →
      (∀ (X' : cfg.NT) (i' k' m' : ℕ), m' ≤ m → i' ≤ k' → k' ≤ s.length →
        ProducesN cfg m' [.nonterminal X'] ((listSlice s i' k').map .terminal) →
        Nonempty (ParseTree (ofCFGRules cfg ruleList) s X' i' k')) →
      Nonempty (SeqTree (ofCFGRules cfg ruleList) s X .uFail altIdx
        (syms.map symbolToAtom) dot i k) := by
    intro X altIdx syms dot
    induction dot with
    | zero =>
      intro i k m hik hks _ hpow _
      rw [List.take_zero] at hpow
      have hnil : listSlice s i k = [] := by
        have hder : cfg.Derives [] ((listSlice s i k).map .terminal) :=
          derives_of_producesN hpow
        generalize hu : ([] : List (Symbol T cfg.NT)) = u at hder
        cases hder using Relation.ReflTransGen.head_induction_on with
        | refl => exact List.map_eq_nil_iff.mp hu.symm
        | head hprod _ =>
          subst hu
          rcases hprod with ⟨r, _, hrew⟩
          have hmem := hrew.nonterminal_input_mem
          cases hmem
      have hik_eq : i = k := eq_of_listSlice_eq_nil hik hks hnil
      subst hik_eq
      exact ⟨.nil i hks⟩
    | succ d ihd =>
      intro i k m hik hks hdot hpow hnt
      have hdlt : d < syms.length := by omega
      have htake : syms.take (d + 1) = syms.take d ++ [syms[d]'hdlt] :=
        List.take_succ_eq_append_getElem hdlt
      rw [htake] at hpow
      rcases hsplit m _ _ _ hpow with ⟨m₁, m₂, w₁, w₂, hsum, hw, hp1, hp2⟩
      let j := i + w₁.length
      have hlen_slice : (listSlice s i k).length = k - i := listSlice_length s hik hks
      have hlen_sum : w₁.length + w₂.length = k - i := by
        have := congrArg List.length hw
        rw [hlen_slice, List.length_append] at this
        exact this.symm
      have hij : i ≤ j := Nat.le_add_right i w₁.length
      have hjk : j ≤ k := by omega
      have hjs : j ≤ s.length := hjk.trans hks
      have hw₁_eq : w₁ = listSlice s i j := by
        have h1 := congrArg (List.take w₁.length) hw
        rw [List.take_left, take_listSlice s (by omega)] at h1
        exact h1.symm
      have hw₂_eq : w₂ = listSlice s j k := by
        have h2 := congrArg (List.drop w₁.length) hw
        rw [List.drop_left, drop_listSlice s] at h2
        exact h2.symm
      rw [hw₁_eq] at hp1
      rw [hw₂_eq] at hp2
      have hprev := ihd i j m₁ hij hjs (by omega) hp1
        (fun X' i' k' m' hm' hi' hk' hp' ↦ hnt X' i' k' m' (by omega) hi' hk' hp')
      rcases hprev with ⟨prev⟩
      have hat : (syms.map symbolToAtom)[d]? = some (symbolToAtom (syms[d]'hdlt)) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hdlt]; rfl
      cases hsym : syms[d]'hdlt with
      | terminal a =>
        rw [hsym] at hat hp2
        have hterm_eq :
            ([Symbol.terminal a] : List (Symbol T cfg.NT)) =
              (listSlice s j k).map Symbol.terminal := by
          have hder : cfg.Derives [.terminal a] ((listSlice s j k).map .terminal) :=
            derives_of_producesN hp2
          generalize hu : ([Symbol.terminal a] : List (Symbol T cfg.NT)) = u at hder
          cases hder using Relation.ReflTransGen.head_induction_on with
          | refl => exact rfl
          | head hprod _ =>
            subst hu
            rcases hprod with ⟨r, _, hrew⟩
            have hmem := hrew.nonterminal_input_mem
            simp at hmem
        have hslice_eq : listSlice s j k = [a] := by
          cases hsl : listSlice s j k with
          | nil => rw [hsl] at hterm_eq; simp at hterm_eq
          | cons c cs =>
            rw [hsl] at hterm_eq
            simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq] at hterm_eq
            have hcs : cs = [] := List.map_eq_nil_iff.mp hterm_eq.2.symm
            rw [hterm_eq.1, hcs]
        rcases (listSlice_eq_singleton_iff hjk hks).mp hslice_eq with ⟨hget, rfl⟩
        exact ⟨.snocTerm prev hat hget⟩
      | nonterminal A =>
        rw [hsym] at hat hp2
        rcases hnt A j k m₂ (by omega) hjk hks hp2 with ⟨child⟩
        exact ⟨.snocNt prev hat child⟩
  have hmain : ∀ (steps : ℕ) (X : cfg.NT) (i k : ℕ),
      i ≤ k → k ≤ s.length →
      ProducesN cfg steps [.nonterminal X] ((listSlice s i k).map .terminal) →
      Nonempty (ParseTree (ofCFGRules cfg ruleList) s X i k) := by
    intro steps
    induction steps using Nat.strong_induction_on with
    | _ steps ih =>
      intro X i k hik hks hpow
      generalize hu : ([Symbol.nonterminal X] : List (Symbol T cfg.NT)) = u at hpow
      generalize hv : (listSlice s i k).map Symbol.terminal = v at hpow
      cases hpow with
      | zero =>
        have hzero : [Symbol.nonterminal X] = (listSlice s i k).map Symbol.terminal :=
          hu.trans hv.symm
        cases hsl : listSlice s i k with
        | nil => rw [hsl] at hzero; simp at hzero
        | cons c cs => rw [hsl] at hzero; simp at hzero
      | @succ m _ mid _ hprod hrest =>
        subst hu; subst hv
        rcases hprod with ⟨r, hr, hrew⟩
        rcases (ContextFreeRule.rewrites_iff).mp hrew with ⟨p, q, heq, rfl⟩
        have hp_nil : p = [] := by
          cases p with
          | nil => rfl
          | cons _ _ =>
            have := congrArg List.length heq
            simp at this
        subst hp_nil
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hx, rfl⟩
        cases hx
        simp only [List.append_nil] at hrest
        have hrmem : r ∈ ruleList.filter (fun r' ↦ decide (r'.input = r.input)) := by
          rw [List.mem_filter]
          exact ⟨(hrl r).mpr hr, by simp⟩
        have haltmem : r.output.map symbolToAtom ∈
            ((ofCFGRules cfg ruleList).rules r.input).alts :=
          List.mem_map.mpr ⟨r, hrmem, rfl⟩
        rcases List.getElem_of_mem haltmem with ⟨altIdx, haltIdx, halt_eq⟩
        have halt : ((ofCFGRules cfg ruleList).rules r.input).alts[altIdx]? =
            some (r.output.map symbolToAtom) := by
          rw [List.getElem?_eq_getElem haltIdx, halt_eq]
        cases hout : r.output with
        | nil =>
          rw [hout] at hrest halt
          simp only [List.map_nil] at halt
          have hder : cfg.Derives [] ((listSlice s i k).map .terminal) :=
            derives_of_producesN hrest
          have hnil : listSlice s i k = [] := by
            generalize hu : ([] : List (Symbol T cfg.NT)) = u at hder
            cases hder using Relation.ReflTransGen.head_induction_on with
            | refl => exact List.map_eq_nil_iff.mp hu.symm
            | head hprod' _ =>
              subst hu
              rcases hprod' with ⟨r', _, hrew'⟩
              have := hrew'.nonterminal_input_mem
              cases this
          have hik_eq : i = k := eq_of_listSlice_eq_nil hik hks hnil
          subst hik_eq
          exact ⟨.empty r.input .uFail altIdx i halt hks⟩
        | cons hd tl =>
          have hne : 0 < (r.output.map symbolToAtom).length := by
            rw [hout]; simp
          have hrest' : ProducesN cfg m (r.output.take r.output.length)
              ((listSlice s i k).map .terminal) := by
            simpa [List.take_length] using hrest
          have hchild_tree :
              Nonempty (SeqTree (ofCFGRules cfg ruleList) s r.input .uFail altIdx
                (r.output.map symbolToAtom) (r.output.map symbolToAtom).length i k) := by
            rw [List.length_map]
            exact hseq r.input altIdx r.output r.output.length i k m hik hks (Nat.le_refl _)
              hrest' (fun X' i' k' m' hm' hi' hk' hp' ↦
                ih m' (by omega) X' i' k' hi' hk' hp')
          rcases hchild_tree with ⟨ch⟩
          exact ⟨.node r.input .uFail altIdx (r.output.map symbolToAtom) halt hne i k ch⟩
  rcases exists_producesN_of_derives h with ⟨steps, hpow⟩
  exact hmain steps X i k hik hks hpow

/-- Exact equivalence between Mathlib's `ContextFreeGrammar.Derives` and `ParseTree` existence
in the unordered-choice PEGLL grammar `ofCFGRules cfg ruleList`. -/
theorem ofCFGRules_derives_iff_parseTree (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)}
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules)
    {s : List T} {X : cfg.NT} {i k : ℕ} (hik : i ≤ k) (hks : k ≤ s.length) :
    cfg.Derives [.nonterminal X] ((listSlice s i k).map .terminal) ↔
      Nonempty (ParseTree (ofCFGRules cfg ruleList) s X i k) :=
  ⟨ofCFGRules_parseTree_of_derives cfg hrl hik hks,
   fun ⟨t⟩ ↦ ofCFGRules_derives_of_parseTree cfg hrl t⟩

/-- Exact equivalence between Mathlib's `ContextFreeGrammar.language` membership and full-input
`ParseTree` existence in `ofCFGRules cfg ruleList`. -/
theorem ofCFGRules_mem_language_iff (cfg : ContextFreeGrammar T) [DecidableEq cfg.NT]
    {ruleList : List (ContextFreeRule T cfg.NT)}
    (hrl : ∀ r, r ∈ ruleList ↔ r ∈ cfg.rules) (w : List T) :
    w ∈ cfg.language ↔ Nonempty (ParseTree (ofCFGRules cfg ruleList) w cfg.initial 0 w.length) := by
  rw [ContextFreeGrammar.mem_language_iff]
  have h := ofCFGRules_derives_iff_parseTree cfg hrl (s := w) (X := cfg.initial)
    (Nat.zero_le w.length) (Nat.le_refl w.length)
  rwa [listSlice_zero_length] at h

end Embeddings

end Papers.arxiv_2205_04600

end
