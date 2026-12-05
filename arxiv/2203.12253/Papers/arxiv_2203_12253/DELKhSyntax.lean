module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.InfoModels

/-!
# Dynamic Epistemic Language of Knowing How (`arXiv:2203.12253`, Section 3.1)

Syntax of the dynamic epistemic language of knowing how $\mathbf{DELKh}$ (`DELKhFormula`) and its
$\mathsf{Kh}$-free ($\mathbf{DEL}$) and epistemic ($\mathbf{EL}$) fragments (`IsKhFree`,
`IsEpistemic`), embeddings of propositional formulas (`ofIntFormula`), finite conjunction and
disjunction combinators (`listOr`, `listAnd`, `finOr`, `finAnd`), and single-hole syntactic
contexts outside $\mathsf{Kh}$ (`DELKhContext`).

## Main declarations

- `Papers.arxiv_2203_12253.DELKhFormula`, `Papers.arxiv_2203_12253.DELKhFormula.neg`,
  `Papers.arxiv_2203_12253.DELKhFormula.top`, `Papers.arxiv_2203_12253.DELKhFormula.biimp`,
  `Papers.arxiv_2203_12253.DELKhFormula.kHat`, `Papers.arxiv_2203_12253.DELKhFormula.khHat`,
  `Papers.arxiv_2203_12253.DELKhFormula.dia`,
  `Papers.arxiv_2203_12253.DELKhFormula.ofIntFormula`,
  `Papers.arxiv_2203_12253.DELKhFormula.ofIntFormula_injective`.
- `Papers.arxiv_2203_12253.DELKhFormula.listOr`, `Papers.arxiv_2203_12253.DELKhFormula.listAnd`,
  `Papers.arxiv_2203_12253.DELKhFormula.finOr`, `Papers.arxiv_2203_12253.DELKhFormula.finAnd`.
- `Papers.arxiv_2203_12253.DELKhFormula.IsKhFree`,
  `Papers.arxiv_2203_12253.DELKhFormula.IsEpistemic`,
  `Papers.arxiv_2203_12253.DELKhFormula.IsEpistemic.isKhFree`.
- `Papers.arxiv_2203_12253.DELKhContext`, `Papers.arxiv_2203_12253.DELKhContext.plug`,
  `Papers.arxiv_2203_12253.DELKhContext.IsKhFree`,
  `Papers.arxiv_2203_12253.DELKhContext.IsEpistemic`.

## Source correspondence

Corresponds to Section 3.1 (, L595–600) and Section 4 (`\rRE`, L1392) of
`main.tex`:
- Language $\mathbf{DELKh}$ and fragments $\mathbf{DEL}$, $\mathbf{EL}$ (L595–600):
  `DELKhFormula`, `DELKhFormula.kHat`, `DELKhFormula.khHat`, `DELKhFormula.dia`,
  `DELKhFormula.IsKhFree`, `DELKhFormula.IsEpistemic`.
- Single-hole contexts outside $\mathsf{Kh}$ (L1392): `DELKhContext`, `DELKhContext.plug`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u

/-! ### Language $\mathbf{DELKh}$, Fragments, and Single-Hole Contexts -/

/-- Formulas of the Dynamic Epistemic Language of Knowing How $\mathbf{DELKh}$ over propositional
atoms `P : Type u`: classical connectives, know-that (`k`), know-how over propositional formulas
(`kh`), and dynamic update (`box`). -/
inductive DELKhFormula (P : Type u) : Type u where
  /-- Propositional variable `p : P`. -/
  | var (p : P) : DELKhFormula P
  /-- Falsum constant `⊥`. -/
  | bot : DELKhFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : DELKhFormula P) : DELKhFormula P
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : DELKhFormula P) : DELKhFormula P
  /-- Material implication `φ → ψ`. -/
  | imp (φ ψ : DELKhFormula P) : DELKhFormula P
  /-- Know-that epistemic modality `K φ`. -/
  | k (φ : DELKhFormula P) : DELKhFormula P
  /-- Know-how modality `Kh α` applied to a propositional (`IntFormula`) argument `α`. -/
  | kh (α : IntFormula P) : DELKhFormula P
  /-- Dynamic submodel-update modality `□ φ`. -/
  | box (φ : DELKhFormula P) : DELKhFormula P
  deriving DecidableEq

namespace DELKhFormula

section Syntax

variable {P : Type u}

/-- Syntactic negation `¬ φ := φ → ⊥`. -/
def neg (φ : DELKhFormula P) : DELKhFormula P :=
  φ.imp .bot

lemma neg_def (φ : DELKhFormula P) : φ.neg = φ.imp .bot := rfl

@[simp, grind =]
lemma neg_inj {φ ψ : DELKhFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩

/-- Syntactic verum `⊤ := ⊥ → ⊥`. -/
def top : DELKhFormula P :=
  (.bot : DELKhFormula P).imp .bot

lemma top_def : (top : DELKhFormula P) = (.bot : DELKhFormula P).imp .bot := rfl

/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : DELKhFormula P) : DELKhFormula P :=
  (φ.imp ψ).and (ψ.imp φ)

lemma biimp_def (φ ψ : DELKhFormula P) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Dual epistemic modality `K̂ φ := ¬ K ¬ φ`. -/
def kHat (φ : DELKhFormula P) : DELKhFormula P :=
  (k φ.neg).neg

lemma kHat_def (φ : DELKhFormula P) : φ.kHat = (k φ.neg).neg := rfl

/-- Dual know-how modality `Kĥ α := ¬ Kh ¬ α` (for `α : IntFormula P`). -/
def khHat (α : IntFormula P) : DELKhFormula P :=
  (kh α.neg).neg

lemma khHat_def (α : IntFormula P) : khHat α = (kh α.neg).neg := rfl

/-- Dual dynamic modality `◇ φ := ¬ □ ¬ φ`. -/
def dia (φ : DELKhFormula P) : DELKhFormula P :=
  (box φ.neg).neg

lemma dia_def (φ : DELKhFormula P) : φ.dia = (box φ.neg).neg := rfl

/-- Canonical `Inhabited` instance on `DELKhFormula P`, inhabited by `bot`. -/
instance instInhabited : Inhabited (DELKhFormula P) := ⟨.bot⟩

/-- Falsum `bot` and verum `top` are distinct formulas. -/
theorem bot_ne_top : (.bot : DELKhFormula P) ≠ .top := nofun

/-- Every formula type `DELKhFormula P` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial (DELKhFormula P) :=
  ⟨⟨.bot, .top, bot_ne_top⟩⟩

/-- Canonical embedding of propositional formulas `IntFormula P` into `DELKhFormula P`. -/
def ofIntFormula : IntFormula P → DELKhFormula P
  | .var p => .var p
  | .bot => .bot
  | .and α β => (ofIntFormula α).and (ofIntFormula β)
  | .or α β => (ofIntFormula α).or (ofIntFormula β)
  | .imp α β => (ofIntFormula α).imp (ofIntFormula β)

lemma ofIntFormula_def (α : IntFormula P) :
    ofIntFormula α = match α with
      | .var p => .var p
      | .bot => .bot
      | .and β γ => (ofIntFormula β).and (ofIntFormula γ)
      | .or β γ => (ofIntFormula β).or (ofIntFormula γ)
      | .imp β γ => (ofIntFormula β).imp (ofIntFormula γ) := by
  cases α <;> rfl

@[simp, grind =]
lemma ofIntFormula_var (p : P) : ofIntFormula (.var p) = .var p := rfl

@[simp, grind =]
lemma ofIntFormula_bot : ofIntFormula (.bot : IntFormula P) = .bot := rfl

@[simp, grind =]
lemma ofIntFormula_and (α β : IntFormula P) :
    ofIntFormula (α.and β) = (ofIntFormula α).and (ofIntFormula β) := rfl

@[simp, grind =]
lemma ofIntFormula_or (α β : IntFormula P) :
    ofIntFormula (α.or β) = (ofIntFormula α).or (ofIntFormula β) := rfl

@[simp, grind =]
lemma ofIntFormula_imp (α β : IntFormula P) :
    ofIntFormula (α.imp β) = (ofIntFormula α).imp (ofIntFormula β) := rfl

@[simp, grind =]
lemma ofIntFormula_top : ofIntFormula (.top : IntFormula P) = .top := rfl

@[simp, grind =]
lemma ofIntFormula_neg (α : IntFormula P) :
    ofIntFormula α.neg = (ofIntFormula α).neg := rfl

@[simp, grind =]
lemma ofIntFormula_biimp (α β : IntFormula P) :
    ofIntFormula (α.biimp β) = (ofIntFormula α).biimp (ofIntFormula β) := rfl

@[grind =]
lemma ofIntFormula_bigOr (f : ℕ → IntFormula P) :
    ∀ k : ℕ, ofIntFormula (IntFormula.bigOr f k) =
      match k with
      | 0 => ofIntFormula (f 0)
      | n + 1 => (ofIntFormula (IntFormula.bigOr f n)).or (ofIntFormula (f (n + 1)))
  | 0 => rfl
  | _ + 1 => rfl

/-- The embedding `ofIntFormula : IntFormula P → DELKhFormula P` is injective. -/
theorem ofIntFormula_injective : Function.Injective (ofIntFormula (P := P)) := by
  intro α
  induction α with
  | var p =>
    intro β h
    cases β with
    | var q => exact congrArg IntFormula.var (var.inj h)
    | _ => cases h
  | bot =>
    intro β h
    cases β with
    | bot => rfl
    | _ => cases h
  | and α₁ α₂ ih₁ ih₂ =>
    intro β h
    cases β with
    | and β₁ β₂ =>
      obtain ⟨h₁, h₂⟩ := and.inj h
      exact congrArg₂ IntFormula.and (ih₁ h₁) (ih₂ h₂)
    | _ => cases h
  | or α₁ α₂ ih₁ ih₂ =>
    intro β h
    cases β with
    | or β₁ β₂ =>
      obtain ⟨h₁, h₂⟩ := or.inj h
      exact congrArg₂ IntFormula.or (ih₁ h₁) (ih₂ h₂)
    | _ => cases h
  | imp α₁ α₂ ih₁ ih₂ =>
    intro β h
    cases β with
    | imp β₁ β₂ =>
      obtain ⟨h₁, h₂⟩ := imp.inj h
      exact congrArg₂ IntFormula.imp (ih₁ h₁) (ih₂ h₂)
    | _ => cases h

/-- Finite right-associated disjunction of a list of `DELKhFormula`s (`[] ↦ ⊥`). -/
def listOr : List (DELKhFormula P) → DELKhFormula P
  | [] => .bot
  | a :: l => a.or (listOr l)

@[simp, grind =]
lemma listOr_nil : listOr ([] : List (DELKhFormula P)) = .bot := rfl

@[simp, grind =]
lemma listOr_cons (a : DELKhFormula P) (l : List (DELKhFormula P)) :
    listOr (a :: l) = a.or (listOr l) := rfl

@[simp, grind =]
lemma listOr_append (l₁ l₂ : List (DELKhFormula P)) :
    listOr (l₁ ++ l₂) = l₁.foldr DELKhFormula.or (listOr l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Finite right-associated conjunction of a list of `DELKhFormula`s (`[] ↦ ⊤`). -/
def listAnd : List (DELKhFormula P) → DELKhFormula P
  | [] => .top
  | a :: l => a.and (listAnd l)

@[simp, grind =]
lemma listAnd_nil : listAnd ([] : List (DELKhFormula P)) = .top := rfl

@[simp, grind =]
lemma listAnd_cons (a : DELKhFormula P) (l : List (DELKhFormula P)) :
    listAnd (a :: l) = a.and (listAnd l) := rfl

@[simp, grind =]
lemma listAnd_append (l₁ l₂ : List (DELKhFormula P)) :
    listAnd (l₁ ++ l₂) = l₁.foldr DELKhFormula.and (listAnd l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Finite right-associated disjunction of a `Fin n`-indexed family (`0 ↦ ⊥`). -/
def finOr : ∀ {n : ℕ}, (Fin n → DELKhFormula P) → DELKhFormula P
  | 0, _ => .bot
  | _ + 1, f => (f 0).or (finOr fun i ↦ f i.succ)

@[simp, grind =]
lemma finOr_zero (f : Fin 0 → DELKhFormula P) : finOr f = .bot := rfl

@[simp, grind =]
lemma finOr_succ {n : ℕ} (f : Fin (n + 1) → DELKhFormula P) :
    finOr f = (f 0).or (finOr fun i ↦ f i.succ) := rfl

/-- Finite right-associated conjunction of a `Fin n`-indexed family (`0 ↦ ⊤`). -/
def finAnd : ∀ {n : ℕ}, (Fin n → DELKhFormula P) → DELKhFormula P
  | 0, _ => .top
  | _ + 1, f => (f 0).and (finAnd fun i ↦ f i.succ)

@[simp, grind =]
lemma finAnd_zero (f : Fin 0 → DELKhFormula P) : finAnd f = .top := rfl

@[simp, grind =]
lemma finAnd_succ {n : ℕ} (f : Fin (n + 1) → DELKhFormula P) :
    finAnd f = (f 0).and (finAnd fun i ↦ f i.succ) := rfl

/-- Predicate characterizing the $\mathsf{Kh}$-free fragment $\mathbf{DEL}$ of $\mathbf{DELKh}$. -/
def IsKhFree : DELKhFormula P → Prop
  | .var _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsKhFree ∧ ψ.IsKhFree
  | .k φ | .box φ => φ.IsKhFree
  | .kh _ => False

lemma isKhFree_def (φ : DELKhFormula P) :
    φ.IsKhFree = match φ with
      | .var _ | .bot => True
      | .and ψ χ | .or ψ χ | .imp ψ χ => ψ.IsKhFree ∧ χ.IsKhFree
      | .k ψ | .box ψ => ψ.IsKhFree
      | .kh _ => False := by
  cases φ <;> rfl

@[simp, grind =]
lemma isKhFree_var (p : P) : (var p).IsKhFree ↔ True := Iff.rfl

@[simp, grind =]
lemma isKhFree_bot : (bot : DELKhFormula P).IsKhFree ↔ True := Iff.rfl

@[simp, grind =]
lemma isKhFree_and (φ ψ : DELKhFormula P) :
    (φ.and ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_or (φ ψ : DELKhFormula P) :
    (φ.or ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_imp (φ ψ : DELKhFormula P) :
    (φ.imp ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_k (φ : DELKhFormula P) : (k φ).IsKhFree ↔ φ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_kh (α : IntFormula P) : (kh α).IsKhFree ↔ False := Iff.rfl

@[simp, grind =]
lemma isKhFree_box (φ : DELKhFormula P) : (box φ).IsKhFree ↔ φ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_top : (top : DELKhFormula P).IsKhFree ↔ True := by
  simp [top_def]

@[simp, grind =]
lemma isKhFree_neg (φ : DELKhFormula P) : φ.neg.IsKhFree ↔ φ.IsKhFree := by
  simp [neg_def]

@[simp, grind =]
lemma isKhFree_biimp (φ ψ : DELKhFormula P) :
    (φ.biimp ψ).IsKhFree ↔ φ.IsKhFree ∧ ψ.IsKhFree := by
  simp only [biimp_def, isKhFree_and, isKhFree_imp]
  tauto

@[simp, grind =]
lemma isKhFree_kHat (φ : DELKhFormula P) : φ.kHat.IsKhFree ↔ φ.IsKhFree := by
  simp [kHat_def]

@[simp, grind =]
lemma isKhFree_khHat (α : IntFormula P) : (khHat α).IsKhFree ↔ False := by
  simp [khHat_def]

@[simp, grind =]
lemma isKhFree_dia (φ : DELKhFormula P) : φ.dia.IsKhFree ↔ φ.IsKhFree := by
  simp [dia_def]

/-- Predicate characterizing the epistemic fragment $\mathbf{EL}$ ($\mathsf{Kh}$-free and
$\Box$-free) of $\mathbf{DELKh}$. -/
def IsEpistemic : DELKhFormula P → Prop
  | .var _ | .bot => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsEpistemic ∧ ψ.IsEpistemic
  | .k φ => φ.IsEpistemic
  | .kh _ | .box _ => False

lemma isEpistemic_def (φ : DELKhFormula P) :
    φ.IsEpistemic = match φ with
      | .var _ | .bot => True
      | .and ψ χ | .or ψ χ | .imp ψ χ => ψ.IsEpistemic ∧ χ.IsEpistemic
      | .k ψ => ψ.IsEpistemic
      | .kh _ | .box _ => False := by
  cases φ <;> rfl

@[simp, grind =]
lemma isEpistemic_var (p : P) : (var p).IsEpistemic ↔ True := Iff.rfl

@[simp, grind =]
lemma isEpistemic_bot : (bot : DELKhFormula P).IsEpistemic ↔ True := Iff.rfl

@[simp, grind =]
lemma isEpistemic_and (φ ψ : DELKhFormula P) :
    (φ.and ψ).IsEpistemic ↔ φ.IsEpistemic ∧ ψ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_or (φ ψ : DELKhFormula P) :
    (φ.or ψ).IsEpistemic ↔ φ.IsEpistemic ∧ ψ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_imp (φ ψ : DELKhFormula P) :
    (φ.imp ψ).IsEpistemic ↔ φ.IsEpistemic ∧ ψ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_k (φ : DELKhFormula P) : (k φ).IsEpistemic ↔ φ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_kh (α : IntFormula P) : (kh α).IsEpistemic ↔ False := Iff.rfl

@[simp, grind =]
lemma isEpistemic_box (φ : DELKhFormula P) : (box φ).IsEpistemic ↔ False := Iff.rfl

@[simp, grind =]
lemma isEpistemic_top : (top : DELKhFormula P).IsEpistemic ↔ True := by
  simp [top_def]

@[simp, grind =]
lemma isEpistemic_neg (φ : DELKhFormula P) : φ.neg.IsEpistemic ↔ φ.IsEpistemic := by
  simp [neg_def]

@[simp, grind =]
lemma isEpistemic_biimp (φ ψ : DELKhFormula P) :
    (φ.biimp ψ).IsEpistemic ↔ φ.IsEpistemic ∧ ψ.IsEpistemic := by
  simp only [biimp_def, isEpistemic_and, isEpistemic_imp]
  tauto

@[simp, grind =]
lemma isEpistemic_kHat (φ : DELKhFormula P) : φ.kHat.IsEpistemic ↔ φ.IsEpistemic := by
  simp [kHat_def]

@[simp, grind =]
lemma isEpistemic_khHat (α : IntFormula P) : (khHat α).IsEpistemic ↔ False := by
  simp [khHat_def]

@[simp, grind =]
lemma isEpistemic_dia (φ : DELKhFormula P) : φ.dia.IsEpistemic ↔ False := by
  simp [dia_def]

/-- Every epistemic ($\mathbf{EL}$) formula is $\mathsf{Kh}$-free ($\mathbf{DEL}$). -/
theorem IsEpistemic.isKhFree {φ : DELKhFormula P} (h : φ.IsEpistemic) : φ.IsKhFree := by
  induction φ with
  | var _ | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | k _ ih => exact ih h
  | kh _ | box _ => exact h.elim

/-- Every embedded propositional formula `ofIntFormula α` is in the epistemic fragment
$\mathbf{EL}$. -/
@[simp]
theorem isEpistemic_ofIntFormula (α : IntFormula P) : (ofIntFormula α).IsEpistemic := by
  induction α with
  | var _ | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Every embedded propositional formula `ofIntFormula α` is $\mathsf{Kh}$-free ($\mathbf{DEL}$).
-/
@[simp]
theorem isKhFree_ofIntFormula (α : IntFormula P) : (ofIntFormula α).IsKhFree :=
  (isEpistemic_ofIntFormula α).isKhFree

@[simp, grind =]
lemma isKhFree_listOr (l : List (DELKhFormula P)) :
    (listOr l).IsKhFree ↔ ∀ φ ∈ l, φ.IsKhFree := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma isKhFree_listAnd (l : List (DELKhFormula P)) :
    (listAnd l).IsKhFree ↔ ∀ φ ∈ l, φ.IsKhFree := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma isKhFree_finOr {n : ℕ} (f : Fin n → DELKhFormula P) :
    (finOr f).IsKhFree ↔ ∀ i, (f i).IsKhFree := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [finOr_succ, isKhFree_or, ih, Fin.forall_fin_succ]

@[simp, grind =]
lemma isKhFree_finAnd {n : ℕ} (f : Fin n → DELKhFormula P) :
    (finAnd f).IsKhFree ↔ ∀ i, (f i).IsKhFree := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [finAnd_succ, isKhFree_and, ih, Fin.forall_fin_succ]

@[simp, grind =]
lemma isEpistemic_listOr (l : List (DELKhFormula P)) :
    (listOr l).IsEpistemic ↔ ∀ φ ∈ l, φ.IsEpistemic := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma isEpistemic_listAnd (l : List (DELKhFormula P)) :
    (listAnd l).IsEpistemic ↔ ∀ φ ∈ l, φ.IsEpistemic := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp, grind =]
lemma isEpistemic_finOr {n : ℕ} (f : Fin n → DELKhFormula P) :
    (finOr f).IsEpistemic ↔ ∀ i, (f i).IsEpistemic := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [finOr_succ, isEpistemic_or, ih, Fin.forall_fin_succ]

@[simp, grind =]
lemma isEpistemic_finAnd {n : ℕ} (f : Fin n → DELKhFormula P) :
    (finAnd f).IsEpistemic ↔ ∀ i, (f i).IsEpistemic := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [finAnd_succ, isEpistemic_and, ih, Fin.forall_fin_succ]

end Syntax

end DELKhFormula

/-- Single-hole syntactic context in $\mathbf{DELKh}$ whose hole occurs strictly outside the scope
of any `kh` modality. -/
inductive DELKhContext (P : Type u) : Type u where
  /-- The single hole `[_]`. -/
  | hole : DELKhContext P
  /-- Left conjunct context `C ∧ ψ`. -/
  | andL (C : DELKhContext P) (ψ : DELKhFormula P) : DELKhContext P
  /-- Right conjunct context `φ ∧ C`. -/
  | andR (φ : DELKhFormula P) (C : DELKhContext P) : DELKhContext P
  /-- Left disjunct context `C ∨ ψ`. -/
  | orL (C : DELKhContext P) (ψ : DELKhFormula P) : DELKhContext P
  /-- Right disjunct context `φ ∨ C`. -/
  | orR (φ : DELKhFormula P) (C : DELKhContext P) : DELKhContext P
  /-- Antecedent context `C → ψ`. -/
  | impL (C : DELKhContext P) (ψ : DELKhFormula P) : DELKhContext P
  /-- Consequent context `φ → C`. -/
  | impR (φ : DELKhFormula P) (C : DELKhContext P) : DELKhContext P
  /-- Epistemic context `K C`. -/
  | k (C : DELKhContext P) : DELKhContext P
  /-- Dynamic-update context `□ C`. -/
  | box (C : DELKhContext P) : DELKhContext P
  deriving DecidableEq

namespace DELKhContext

section Plug

variable {P : Type u}

/-- Substitute a formula `θ` into the hole of a `DELKhContext`. -/
def plug : DELKhContext P → DELKhFormula P → DELKhFormula P
  | .hole, θ => θ
  | .andL C ψ, θ => (C.plug θ).and ψ
  | .andR φ C, θ => φ.and (C.plug θ)
  | .orL C ψ, θ => (C.plug θ).or ψ
  | .orR φ C, θ => φ.or (C.plug θ)
  | .impL C ψ, θ => (C.plug θ).imp ψ
  | .impR φ C, θ => φ.imp (C.plug θ)
  | .k C, θ => .k (C.plug θ)
  | .box C, θ => .box (C.plug θ)

@[simp, grind =]
lemma plug_hole (θ : DELKhFormula P) : (hole : DELKhContext P).plug θ = θ := rfl

@[simp, grind =]
lemma plug_andL (C : DELKhContext P) (ψ θ : DELKhFormula P) :
    (C.andL ψ).plug θ = (C.plug θ).and ψ := rfl

@[simp, grind =]
lemma plug_andR (φ : DELKhFormula P) (C : DELKhContext P) (θ : DELKhFormula P) :
    (andR φ C).plug θ = φ.and (C.plug θ) := rfl

@[simp, grind =]
lemma plug_orL (C : DELKhContext P) (ψ θ : DELKhFormula P) :
    (C.orL ψ).plug θ = (C.plug θ).or ψ := rfl

@[simp, grind =]
lemma plug_orR (φ : DELKhFormula P) (C : DELKhContext P) (θ : DELKhFormula P) :
    (orR φ C).plug θ = φ.or (C.plug θ) := rfl

@[simp, grind =]
lemma plug_impL (C : DELKhContext P) (ψ θ : DELKhFormula P) :
    (C.impL ψ).plug θ = (C.plug θ).imp ψ := rfl

@[simp, grind =]
lemma plug_impR (φ : DELKhFormula P) (C : DELKhContext P) (θ : DELKhFormula P) :
    (impR φ C).plug θ = φ.imp (C.plug θ) := rfl

@[simp, grind =]
lemma plug_k (C : DELKhContext P) (θ : DELKhFormula P) :
    (k C).plug θ = .k (C.plug θ) := rfl

@[simp, grind =]
lemma plug_box (C : DELKhContext P) (θ : DELKhFormula P) :
    (box C).plug θ = .box (C.plug θ) := rfl

/-- Predicate characterizing $\mathsf{Kh}$-free single-hole contexts. -/
def IsKhFree : DELKhContext P → Prop
  | .hole => True
  | .andL C ψ | .orL C ψ | .impL C ψ => C.IsKhFree ∧ ψ.IsKhFree
  | .andR φ C | .orR φ C | .impR φ C => φ.IsKhFree ∧ C.IsKhFree
  | .k C | .box C => C.IsKhFree

@[simp, grind =]
lemma isKhFree_hole : (hole : DELKhContext P).IsKhFree ↔ True := Iff.rfl

@[simp, grind =]
lemma isKhFree_andL (C : DELKhContext P) (ψ : DELKhFormula P) :
    (C.andL ψ).IsKhFree ↔ C.IsKhFree ∧ ψ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_andR (φ : DELKhFormula P) (C : DELKhContext P) :
    (andR φ C).IsKhFree ↔ φ.IsKhFree ∧ C.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_orL (C : DELKhContext P) (ψ : DELKhFormula P) :
    (C.orL ψ).IsKhFree ↔ C.IsKhFree ∧ ψ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_orR (φ : DELKhFormula P) (C : DELKhContext P) :
    (orR φ C).IsKhFree ↔ φ.IsKhFree ∧ C.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_impL (C : DELKhContext P) (ψ : DELKhFormula P) :
    (C.impL ψ).IsKhFree ↔ C.IsKhFree ∧ ψ.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_impR (φ : DELKhFormula P) (C : DELKhContext P) :
    (impR φ C).IsKhFree ↔ φ.IsKhFree ∧ C.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_k (C : DELKhContext P) : (k C).IsKhFree ↔ C.IsKhFree := Iff.rfl

@[simp, grind =]
lemma isKhFree_box (C : DELKhContext P) : (box C).IsKhFree ↔ C.IsKhFree := Iff.rfl

/-- Predicate characterizing epistemic ($\mathsf{Kh}$-free and $\Box$-free) single-hole contexts.
-/
def IsEpistemic : DELKhContext P → Prop
  | .hole => True
  | .andL C ψ | .orL C ψ | .impL C ψ => C.IsEpistemic ∧ ψ.IsEpistemic
  | .andR φ C | .orR φ C | .impR φ C => φ.IsEpistemic ∧ C.IsEpistemic
  | .k C => C.IsEpistemic
  | .box _ => False

@[simp, grind =]
lemma isEpistemic_hole : (hole : DELKhContext P).IsEpistemic ↔ True := Iff.rfl

@[simp, grind =]
lemma isEpistemic_andL (C : DELKhContext P) (ψ : DELKhFormula P) :
    (C.andL ψ).IsEpistemic ↔ C.IsEpistemic ∧ ψ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_andR (φ : DELKhFormula P) (C : DELKhContext P) :
    (andR φ C).IsEpistemic ↔ φ.IsEpistemic ∧ C.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_orL (C : DELKhContext P) (ψ : DELKhFormula P) :
    (C.orL ψ).IsEpistemic ↔ C.IsEpistemic ∧ ψ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_orR (φ : DELKhFormula P) (C : DELKhContext P) :
    (orR φ C).IsEpistemic ↔ φ.IsEpistemic ∧ C.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_impL (C : DELKhContext P) (ψ : DELKhFormula P) :
    (C.impL ψ).IsEpistemic ↔ C.IsEpistemic ∧ ψ.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_impR (φ : DELKhFormula P) (C : DELKhContext P) :
    (impR φ C).IsEpistemic ↔ φ.IsEpistemic ∧ C.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_k (C : DELKhContext P) : (k C).IsEpistemic ↔ C.IsEpistemic := Iff.rfl

@[simp, grind =]
lemma isEpistemic_box (C : DELKhContext P) : (box C).IsEpistemic ↔ False := Iff.rfl

/-- Plugging a $\mathsf{Kh}$-free formula into a $\mathsf{Kh}$-free context yields a
$\mathsf{Kh}$-free formula. -/
theorem IsKhFree.plug {C : DELKhContext P} {θ : DELKhFormula P}
    (hC : C.IsKhFree) (hθ : θ.IsKhFree) : (C.plug θ).IsKhFree := by
  induction C with
  | hole => exact hθ
  | andL _ _ ih | orL _ _ ih | impL _ _ ih => exact ⟨ih hC.1, hC.2⟩
  | andR _ _ ih | orR _ _ ih | impR _ _ ih => exact ⟨hC.1, ih hC.2⟩
  | k _ ih | box _ ih => exact ih hC

/-- Plugging an epistemic formula into an epistemic context yields an epistemic formula. -/
theorem IsEpistemic.plug {C : DELKhContext P} {θ : DELKhFormula P}
    (hC : C.IsEpistemic) (hθ : θ.IsEpistemic) : (C.plug θ).IsEpistemic := by
  induction C with
  | hole => exact hθ
  | andL _ _ ih | orL _ _ ih | impL _ _ ih => exact ⟨ih hC.1, hC.2⟩
  | andR _ _ ih | orR _ _ ih | impR _ _ ih => exact ⟨hC.1, ih hC.2⟩
  | k _ ih => exact ih hC
  | box _ => exact hC.elim

end Plug

end DELKhContext

end Papers.arxiv_2203_12253
