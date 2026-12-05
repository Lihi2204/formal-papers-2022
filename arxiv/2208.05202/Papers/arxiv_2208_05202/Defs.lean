module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, Raheleh Jalali, "Uniform Lyndon Interpolation for Basic Non-normal Modal and
   Conditional Logics", arXiv:2208.05202, https://arxiv.org/abs/2208.05202. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Data.Set.Defs

import Mathlib.Data.Set.Insert

/-!
# Basic Non-normal Modal and Conditional Logics: Syntax, Weights, Variables, and Interpolation

Core syntactic and logical foundations from Section 2 of Akbar Tabatabai,
Iemhoff, and Jalali (arXiv:2208.05202): modal and conditional languages $\mathcal{L}_\Box$ and
$\mathcal{L}_\triangleright$, formula weights, positive/negative variable sets $V^\pm(\varphi)$,
substitutions, classical tautologies, logics, and interpolation properties.

## Main declarations

- `Papers.arxiv_2208_05202.LogicKind`, `Papers.arxiv_2208_05202.Polarity`,
  `Papers.arxiv_2208_05202.Polarity.dual`
- `Papers.arxiv_2208_05202.Form`, `Papers.arxiv_2208_05202.Form.beq`,
  `Papers.arxiv_2208_05202.Form.beq_iff_eq`, `Papers.arxiv_2208_05202.Form.instDecidableEq`,
  `Papers.arxiv_2208_05202.Form.instInhabited`, `Papers.arxiv_2208_05202.Form.instNontrivial`,
  `Papers.arxiv_2208_05202.Form.modalRec`, `Papers.arxiv_2208_05202.Form.condRec`
- `Papers.arxiv_2208_05202.Form.top`, `Papers.arxiv_2208_05202.Form.neg`,
  `Papers.arxiv_2208_05202.Form.iff`, `Papers.arxiv_2208_05202.Form.conjList`,
  `Papers.arxiv_2208_05202.Form.disjList`
- `Papers.arxiv_2208_05202.Form.paperWeight`, `Papers.arxiv_2208_05202.Form.weight`
- `Papers.arxiv_2208_05202.Form.posVars`, `Papers.arxiv_2208_05202.Form.negVars`,
  `Papers.arxiv_2208_05202.Form.polVars`, `Papers.arxiv_2208_05202.Form.vars`,
  `Papers.arxiv_2208_05202.Form.PolFree`, `Papers.arxiv_2208_05202.Form.VarFree`,
  `Papers.arxiv_2208_05202.Form.posVarList`, `Papers.arxiv_2208_05202.Form.negVarList`,
  `Papers.arxiv_2208_05202.Form.polVarList`
- `Papers.arxiv_2208_05202.Form.subst`, `Papers.arxiv_2208_05202.Form.substOne`
- `Papers.arxiv_2208_05202.Form.evalProp`, `Papers.arxiv_2208_05202.Form.IsTautology`,
  `Papers.arxiv_2208_05202.IsLogic`
- `Papers.arxiv_2208_05202.HasLIP`, `Papers.arxiv_2208_05202.HasCIP`,
  `Papers.arxiv_2208_05202.HasULIP`, `Papers.arxiv_2208_05202.HasUIP`,
  `Papers.arxiv_2208_05202.HasULIP.hasUIP`, `Papers.arxiv_2208_05202.HasULIP.hasLIP`,
  `Papers.arxiv_2208_05202.HasLIP.hasCIP`, `Papers.arxiv_2208_05202.HasUIP.hasCIP`

## Source correspondence

Section 2 (, lines 179–270) of `arXiv:2208.05202`
`Uniform_Lyndon_Interpolation_for_Basic_Non-normal_Modal_and_Conditional_Logics.tex`:
- Languages, abbreviations, and weights (line 181): `LogicKind`, `Form`, `Form.top`, `Form.neg`,
  `Form.iff`, `Form.conjList`, `Form.disjList`, `Form.paperWeight`, `Form.weight`.
- Variable sets and polarities (lines 182–216): `Polarity`, `Polarity.dual`, `Form.posVars`,
  `Form.negVars`, `Form.polVars`, `Form.vars`, `Form.PolFree`, `Form.VarFree`.
- Tautologies and logics (, lines 218–220): `Form.evalProp`, `Form.IsTautology`,
  `IsLogic`.
- Interpolation (, ,
  lines 222–269): `HasLIP`, `HasCIP`, `HasULIP`, `HasUIP`, `HasULIP.hasUIP`, `HasULIP.hasLIP`,
  `HasLIP.hasCIP`, `HasUIP.hasCIP`.

## Formalization Notes

- Section 2 (line 181) defines $w(\bot) = w(p) = 0$ while Section 2.2 (line 570) asserts that every
  rule's premise sequent has strictly smaller weight than its conclusion, including weakening. We
  provide `Form.paperWeight` (assigning `0` to atoms and `.bot` matching Section 2 verbatim) and
  `Form.weight` (assigning `1` to atoms and `.bot` so backward weakening strictly decreases
  sequent weight).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2208_05202

/-! ### Languages and Polarities -/

/-- Discriminator between modal ($\mathcal{L}_\Box$) and conditional ($\mathcal{L}_\triangleright$)
languages. -/
inductive LogicKind : Type
  /-- Modal language $\mathcal{L}_\Box = \{\land, \lor, \to, \bot, \Box\}$. -/
  | modal
  /-- Conditional language $\mathcal{L}_\triangleright =
  \{\land, \lor, \to, \bot, \triangleright\}$. -/
  | conditional
  deriving DecidableEq, Repr

/-- Polarity of a variable occurrence: positive (`pos`) or negative (`neg`). -/
inductive Polarity : Type
  /-- Positive polarity ($+$). -/
  | pos
  /-- Negative polarity ($-$). -/
  | neg
  deriving DecidableEq, Repr

namespace Polarity

/-- Dual polarity swapping `pos` and `neg` ($\circ \mapsto \diamond$). -/
def dual : Polarity → Polarity | .pos => .neg | .neg => .pos

lemma dual_def (pol : Polarity) :
    pol.dual = match pol with | .pos => .neg | .neg => .pos := by cases pol <;> rfl
@[simp, grind =] theorem dual_pos : Polarity.pos.dual = .neg := rfl
@[simp, grind =] theorem dual_neg : Polarity.neg.dual = .pos := rfl
@[simp, grind =] theorem dual_dual (pol : Polarity) : pol.dual.dual = pol := by
  cases pol <;> rfl
@[simp, grind =] theorem dual_inj {pol₁ pol₂ : Polarity} :
    pol₁.dual = pol₂.dual ↔ pol₁ = pol₂ := by cases pol₁ <;> cases pol₂ <;> simp
@[simp] theorem ne_dual (pol : Polarity) : pol ≠ pol.dual := by cases pol <;> decide
@[simp] theorem dual_ne (pol : Polarity) : pol.dual ≠ pol := by cases pol <;> decide

end Polarity

/-! ### Formulas, Equality, Recursors, and Derived Connectives -/

/-- Formulas of $\mathcal{L}_\Box$ (`k = .modal`) and $\mathcal{L}_\triangleright$
(`k = .conditional`) over atomic variables `α`. -/
inductive Form (α : Type u) : LogicKind → Type u
  /-- Atomic variable $p_a$. -/
  | atom {k} (a : α) : Form α k
  /-- Falsum $\bot$. -/
  | bot {k} : Form α k
  /-- Conjunction $\varphi \land \psi$. -/
  | and {k} (φ ψ : Form α k) : Form α k
  /-- Disjunction $\varphi \lor \psi$. -/
  | or {k} (φ ψ : Form α k) : Form α k
  /-- Implication $\varphi \to \psi$. -/
  | imp {k} (φ ψ : Form α k) : Form α k
  /-- Necessity modality $\Box \varphi$ in $\mathcal{L}_\Box$. -/
  | box (φ : Form α .modal) : Form α .modal
  /-- Conditional operator $\varphi \triangleright \psi$ in $\mathcal{L}_\triangleright$. -/
  | cond (φ ψ : Form α .conditional) : Form α .conditional

namespace Form

section BasicInstances

variable {α : Type u}

/-- Boolean structural equality test on `Form α k` given `[DecidableEq α]`. -/
def beq [DecidableEq α] : {k : LogicKind} → Form α k → Form α k → Bool
  | _, .atom a, .atom b => decide (a = b)
  | _, .bot, .bot => true
  | _, .and φ₁ ψ₁, .and φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
  | _, .or φ₁ ψ₁, .or φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
  | _, .imp φ₁ ψ₁, .imp φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
  | .modal, .box φ₁, .box φ₂ => φ₁.beq φ₂
  | .conditional, .cond φ₁ ψ₁, .cond φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
  | _, _, _ => false

lemma beq_def [DecidableEq α] {k : LogicKind} (φ ψ : Form α k) :
    φ.beq ψ = match k, φ, ψ with
      | _, .atom a, .atom b => decide (a = b)
      | _, .bot, .bot => true
      | _, .and φ₁ ψ₁, .and φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
      | _, .or φ₁ ψ₁, .or φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
      | _, .imp φ₁ ψ₁, .imp φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
      | .modal, .box φ₁, .box φ₂ => φ₁.beq φ₂
      | .conditional, .cond φ₁ ψ₁, .cond φ₂ ψ₂ => φ₁.beq φ₂ && ψ₁.beq ψ₂
      | _, _, _ => false := by cases k <;> cases φ <;> cases ψ <;> rfl

private lemma beq_iff_eq_aux [DecidableEq α] :
    ∀ {k : LogicKind} (φ ψ : Form α k), φ.beq ψ = true ↔ φ = ψ := by
  intro k φ
  induction φ with
  | atom a | bot => intro ψ; cases ψ <;> simp [beq]
  | and _ _ ih₁ ih₂ =>
    intro ψ; cases ψ with | and φ₂ ψ₂ => simp [beq, ih₁ φ₂, ih₂ ψ₂] | _ => simp [beq]
  | or _ _ ih₁ ih₂ =>
    intro ψ; cases ψ with | or φ₂ ψ₂ => simp [beq, ih₁ φ₂, ih₂ ψ₂] | _ => simp [beq]
  | imp _ _ ih₁ ih₂ =>
    intro ψ; cases ψ with | imp φ₂ ψ₂ => simp [beq, ih₁ φ₂, ih₂ ψ₂] | _ => simp [beq]
  | box _ ih => intro ψ; cases ψ with | box φ₂ => simp [beq, ih φ₂] | _ => simp [beq]
  | cond _ _ ih₁ ih₂ =>
    intro ψ; cases ψ with | cond φ₂ ψ₂ => simp [beq, ih₁ φ₂, ih₂ ψ₂] | _ => simp [beq]

@[simp, grind =] theorem beq_iff_eq [DecidableEq α] {k : LogicKind} (φ ψ : Form α k) :
    φ.beq ψ = true ↔ φ = ψ := beq_iff_eq_aux φ ψ

/-- Decidable equality on `Form α k` induced by `[DecidableEq α]`. -/
instance instDecidableEq [DecidableEq α] {k : LogicKind} : DecidableEq (Form α k) :=
  fun φ ψ ↦ decidable_of_iff (φ.beq ψ = true) (beq_iff_eq φ ψ)

/-- Default formula `.bot` in `Form α k`. -/
instance instInhabited {k : LogicKind} : Inhabited (Form α k) := ⟨.bot⟩

/-- `Form α k` is nontrivial (`.imp .bot .bot ≠ .bot`). -/
instance instNontrivial {k : LogicKind} : Nontrivial (Form α k) :=
  ⟨⟨.imp .bot .bot, .bot, by intro h; cases h⟩⟩

/-- Structural recursor specialized to modal formulas `Form α .modal`. -/
def modalRec {motive : Form α .modal → Sort v}
    (atom : ∀ a : α, motive (.atom a)) (bot : motive .bot)
    (and : ∀ φ ψ : Form α .modal, motive φ → motive ψ → motive (.and φ ψ))
    (or : ∀ φ ψ : Form α .modal, motive φ → motive ψ → motive (.or φ ψ))
    (imp : ∀ φ ψ : Form α .modal, motive φ → motive ψ → motive (.imp φ ψ))
    (box : ∀ φ : Form α .modal, motive φ → motive (.box φ)) :
    ∀ φ : Form α .modal, motive φ
  | .atom a => atom a | .bot => bot
  | .and φ ψ => and φ ψ (modalRec atom bot and or imp box φ) (modalRec atom bot and or imp box ψ)
  | .or φ ψ => or φ ψ (modalRec atom bot and or imp box φ) (modalRec atom bot and or imp box ψ)
  | .imp φ ψ => imp φ ψ (modalRec atom bot and or imp box φ) (modalRec atom bot and or imp box ψ)
  | .box φ => box φ (modalRec atom bot and or imp box φ)

/-- Structural recursor specialized to conditional formulas `Form α .conditional`. -/
def condRec {motive : Form α .conditional → Sort v}
    (atom : ∀ a : α, motive (.atom a)) (bot : motive .bot)
    (and : ∀ φ ψ : Form α .conditional, motive φ → motive ψ → motive (.and φ ψ))
    (or : ∀ φ ψ : Form α .conditional, motive φ → motive ψ → motive (.or φ ψ))
    (imp : ∀ φ ψ : Form α .conditional, motive φ → motive ψ → motive (.imp φ ψ))
    (cond : ∀ φ ψ : Form α .conditional, motive φ → motive ψ → motive (.cond φ ψ)) :
    ∀ φ : Form α .conditional, motive φ
  | .atom a => atom a | .bot => bot
  | .and φ ψ => and φ ψ (condRec atom bot and or imp cond φ) (condRec atom bot and or imp cond ψ)
  | .or φ ψ => or φ ψ (condRec atom bot and or imp cond φ) (condRec atom bot and or imp cond ψ)
  | .imp φ ψ => imp φ ψ (condRec atom bot and or imp cond φ) (condRec atom bot and or imp cond ψ)
  | .cond φ ψ => cond φ ψ (condRec atom bot and or imp cond φ) (condRec atom bot and or imp cond ψ)

end BasicInstances

section DerivedConnectives

variable {α : Type u} {k : LogicKind}

/-- Derived verum $\top \coloneqq \bot \to \bot$. -/
def top : Form α k := .imp .bot .bot
lemma top_def : (top : Form α k) = .imp .bot .bot := rfl
@[simp] theorem top_ne_bot : (top : Form α k) ≠ .bot := by intro h; cases h
@[simp] theorem bot_ne_top : (.bot : Form α k) ≠ top := by intro h; cases h

/-- Derived negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
def neg (φ : Form α k) : Form α k := .imp φ .bot
lemma neg_def (φ : Form α k) : φ.neg = .imp φ .bot := rfl
@[simp, grind =] theorem neg_inj {φ ψ : Form α k} : φ.neg = ψ.neg ↔ φ = ψ := by simp [neg_def]

/-- Derived biconditional $\varphi \leftrightarrow \psi \coloneqq (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : Form α k) : Form α k := .and (.imp φ ψ) (.imp ψ φ)
lemma iff_def (φ ψ : Form α k) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl
@[simp, grind =] theorem iff_inj {φ₁ ψ₁ φ₂ ψ₂ : Form α k} :
    φ₁.iff ψ₁ = φ₂.iff ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp only [iff_def, and.injEq, imp.injEq]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩⟩

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$, defaulting to $\top$ on `[]`. -/
def conjList : List (Form α k) → Form α k | [] => top | φ :: l => .and φ (conjList l)
lemma conjList_def (l : List (Form α k)) :
    conjList l = match l with | [] => top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl
@[simp, grind =] theorem conjList_nil : conjList ([] : List (Form α k)) = top := rfl
@[simp, grind =] theorem conjList_cons (φ : Form α k) (l : List (Form α k)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$, defaulting to $\bot$ on `[]`. -/
def disjList : List (Form α k) → Form α k | [] => .bot | φ :: l => .or φ (disjList l)
lemma disjList_def (l : List (Form α k)) :
    disjList l = match l with | [] => .bot | φ :: tl => .or φ (disjList tl) := by
  cases l <;> rfl
@[simp, grind =] theorem disjList_nil : disjList ([] : List (Form α k)) = .bot := rfl
@[simp, grind =] theorem disjList_cons (φ : Form α k) (l : List (Form α k)) :
    disjList (φ :: l) = .or φ (disjList l) := rfl

end DerivedConnectives

/-! ### Weights -/

section Weights

variable {α : Type u} {k : LogicKind}

/-- Verbatim Section 2 formula weight, assigning `0` to atoms and `.bot`. -/
def paperWeight : {k : LogicKind} → Form α k → ℕ
  | _, .atom _ | _, .bot => 0
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.paperWeight + ψ.paperWeight + 1
  | .modal, .box φ => φ.paperWeight + 1
  | .conditional, .cond φ ψ => φ.paperWeight + ψ.paperWeight + 1

lemma paperWeight_def (φ : Form α k) :
    φ.paperWeight = match k, φ with
      | _, .atom _ | _, .bot => 0
      | _, .and ψ χ | _, .or ψ χ | _, .imp ψ χ => ψ.paperWeight + χ.paperWeight + 1
      | .modal, .box ψ => ψ.paperWeight + 1
      | .conditional, .cond ψ χ => ψ.paperWeight + χ.paperWeight + 1 := by cases φ <;> rfl

@[simp, grind =] theorem paperWeight_atom (a : α) : (.atom a : Form α k).paperWeight = 0 := rfl
@[simp, grind =] theorem paperWeight_bot : (.bot : Form α k).paperWeight = 0 := rfl
@[simp, grind =] theorem paperWeight_and (φ ψ : Form α k) :
    (φ.and ψ).paperWeight = φ.paperWeight + ψ.paperWeight + 1 := rfl
@[simp, grind =] theorem paperWeight_or (φ ψ : Form α k) :
    (φ.or ψ).paperWeight = φ.paperWeight + ψ.paperWeight + 1 := rfl
@[simp, grind =] theorem paperWeight_imp (φ ψ : Form α k) :
    (φ.imp ψ).paperWeight = φ.paperWeight + ψ.paperWeight + 1 := rfl
@[simp, grind =] theorem paperWeight_box (φ : Form α .modal) :
    φ.box.paperWeight = φ.paperWeight + 1 := rfl
@[simp, grind =] theorem paperWeight_cond (φ ψ : Form α .conditional) :
    (φ.cond ψ).paperWeight = φ.paperWeight + ψ.paperWeight + 1 := rfl
@[simp, grind =] theorem paperWeight_top : (top : Form α k).paperWeight = 1 := rfl
@[simp, grind =] theorem paperWeight_neg (φ : Form α k) :
    φ.neg.paperWeight = φ.paperWeight + 1 := rfl
@[simp, grind =] theorem paperWeight_iff (φ ψ : Form α k) :
    (φ.iff ψ).paperWeight = 2 * φ.paperWeight + 2 * ψ.paperWeight + 3 := by
  simp only [iff_def, paperWeight_and, paperWeight_imp]; omega

/-- Positive formula weight, assigning `1` to atoms and `.bot` so that backward weakening
strictly decreases sequent weight. -/
def weight : {k : LogicKind} → Form α k → ℕ
  | _, .atom _ | _, .bot => 1
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.weight + ψ.weight + 1
  | .modal, .box φ => φ.weight + 1
  | .conditional, .cond φ ψ => φ.weight + ψ.weight + 1

lemma weight_def (φ : Form α k) :
    φ.weight = match k, φ with
      | _, .atom _ | _, .bot => 1
      | _, .and ψ χ | _, .or ψ χ | _, .imp ψ χ => ψ.weight + χ.weight + 1
      | .modal, .box ψ => ψ.weight + 1
      | .conditional, .cond ψ χ => ψ.weight + χ.weight + 1 := by cases φ <;> rfl

@[simp, grind =] theorem weight_atom (a : α) : (.atom a : Form α k).weight = 1 := rfl
@[simp, grind =] theorem weight_bot : (.bot : Form α k).weight = 1 := rfl
@[simp, grind =] theorem weight_and (φ ψ : Form α k) :
    (φ.and ψ).weight = φ.weight + ψ.weight + 1 := rfl
@[simp, grind =] theorem weight_or (φ ψ : Form α k) :
    (φ.or ψ).weight = φ.weight + ψ.weight + 1 := rfl
@[simp, grind =] theorem weight_imp (φ ψ : Form α k) :
    (φ.imp ψ).weight = φ.weight + ψ.weight + 1 := rfl
@[simp, grind =] theorem weight_box (φ : Form α .modal) : φ.box.weight = φ.weight + 1 := rfl
@[simp, grind =] theorem weight_cond (φ ψ : Form α .conditional) :
    (φ.cond ψ).weight = φ.weight + ψ.weight + 1 := rfl
@[simp, grind =] theorem weight_top : (top : Form α k).weight = 3 := rfl
@[simp, grind =] theorem weight_neg (φ : Form α k) : φ.neg.weight = φ.weight + 2 := rfl
@[simp, grind =] theorem weight_iff (φ ψ : Form α k) :
    (φ.iff ψ).weight = 2 * φ.weight + 2 * ψ.weight + 3 := by
  simp only [iff_def, weight_and, weight_imp]; omega

/-- Every formula has positive weight `1 ≤ φ.weight`. -/
theorem one_le_weight (φ : Form α k) : 1 ≤ φ.weight := by cases φ <;> simp

/-- Every formula's `paperWeight` is bounded above by its `weight`. -/
theorem paperWeight_le_weight (φ : Form α k) : φ.paperWeight ≤ φ.weight := by
  induction φ with
  | atom _ | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | cond _ _ ih₁ ih₂ => simp; omega
  | box _ ih => simp; omega

theorem paperWeight_lt_and_left (φ ψ : Form α k) : φ.paperWeight < (φ.and ψ).paperWeight := by
  simp; omega
theorem paperWeight_lt_and_right (φ ψ : Form α k) : ψ.paperWeight < (φ.and ψ).paperWeight := by
  simp; omega
theorem paperWeight_lt_or_left (φ ψ : Form α k) : φ.paperWeight < (φ.or ψ).paperWeight := by
  simp; omega
theorem paperWeight_lt_or_right (φ ψ : Form α k) : ψ.paperWeight < (φ.or ψ).paperWeight := by
  simp; omega
theorem paperWeight_lt_imp_left (φ ψ : Form α k) : φ.paperWeight < (φ.imp ψ).paperWeight := by
  simp; omega
theorem paperWeight_lt_imp_right (φ ψ : Form α k) : ψ.paperWeight < (φ.imp ψ).paperWeight := by
  simp; omega
theorem paperWeight_lt_box (φ : Form α .modal) : φ.paperWeight < φ.box.paperWeight := by simp
theorem paperWeight_lt_cond_left (φ ψ : Form α .conditional) :
    φ.paperWeight < (φ.cond ψ).paperWeight := by simp; omega
theorem paperWeight_lt_cond_right (φ ψ : Form α .conditional) :
    ψ.paperWeight < (φ.cond ψ).paperWeight := by simp; omega
theorem paperWeight_lt_neg (φ : Form α k) : φ.paperWeight < φ.neg.paperWeight := by simp

theorem weight_lt_and_left (φ ψ : Form α k) : φ.weight < (φ.and ψ).weight := by simp; omega
theorem weight_lt_and_right (φ ψ : Form α k) : ψ.weight < (φ.and ψ).weight := by simp; omega
theorem weight_lt_or_left (φ ψ : Form α k) : φ.weight < (φ.or ψ).weight := by simp; omega
theorem weight_lt_or_right (φ ψ : Form α k) : ψ.weight < (φ.or ψ).weight := by simp; omega
theorem weight_lt_imp_left (φ ψ : Form α k) : φ.weight < (φ.imp ψ).weight := by simp; omega
theorem weight_lt_imp_right (φ ψ : Form α k) : ψ.weight < (φ.imp ψ).weight := by simp; omega
theorem weight_lt_box (φ : Form α .modal) : φ.weight < φ.box.weight := by simp
theorem weight_lt_cond_left (φ ψ : Form α .conditional) :
    φ.weight < (φ.cond ψ).weight := by simp; omega
theorem weight_lt_cond_right (φ ψ : Form α .conditional) :
    ψ.weight < (φ.cond ψ).weight := by simp; omega
theorem weight_lt_neg (φ : Form α k) : φ.weight < φ.neg.weight := by simp

end Weights

/-! ### Variable Sets, Polarity Freeness, and Variable Lists -/

section Variables

variable {α : Type u} {k : LogicKind}

/-- Set $V^{\circ}(\varphi)$ of variables occurring with polarity `pol` in `φ`. -/
def polVars (pol : Polarity) : {k : LogicKind} → Form α k → Set α
  | _, .atom a => match pol with | .pos => {a} | .neg => ∅
  | _, .bot => ∅
  | _, .and φ ψ => φ.polVars pol ∪ ψ.polVars pol
  | _, .or φ ψ => φ.polVars pol ∪ ψ.polVars pol
  | _, .imp φ ψ => φ.polVars pol.dual ∪ ψ.polVars pol
  | .modal, .box φ => φ.polVars pol
  | .conditional, .cond φ ψ => φ.polVars pol.dual ∪ ψ.polVars pol

/-- Set $V^+(\varphi)$ of variables occurring positively in `φ`. -/
def posVars (φ : Form α k) : Set α := φ.polVars .pos
/-- Set $V^-(\varphi)$ of variables occurring negatively in `φ`. -/
def negVars (φ : Form α k) : Set α := φ.polVars .neg
/-- Total variable set $V(\varphi) = V^+(\varphi) \cup V^-(\varphi)$ of `φ`. -/
def vars (φ : Form α k) : Set α := φ.posVars ∪ φ.negVars
/-- Predicate stating that `φ` is $p^{\circ}$-free ($p \notin V^{\circ}(\varphi)$). -/
def PolFree (pol : Polarity) (p : α) (φ : Form α k) : Prop := p ∉ φ.polVars pol
/-- Predicate stating that `φ` is $p$-free ($p \notin V(\varphi)$). -/
def VarFree (p : α) (φ : Form α k) : Prop := p ∉ φ.vars

lemma posVars_def (φ : Form α k) : φ.posVars = φ.polVars .pos := rfl
lemma negVars_def (φ : Form α k) : φ.negVars = φ.polVars .neg := rfl
lemma vars_def (φ : Form α k) : φ.vars = φ.posVars ∪ φ.negVars := rfl
lemma polVars_def (pol : Polarity) (φ : Form α k) :
    φ.polVars pol = match k, φ with
      | _, .atom a => match pol with | .pos => {a} | .neg => ∅
      | _, .bot => ∅
      | _, .and ψ χ => ψ.polVars pol ∪ χ.polVars pol
      | _, .or ψ χ => ψ.polVars pol ∪ χ.polVars pol
      | _, .imp ψ χ => ψ.polVars pol.dual ∪ χ.polVars pol
      | .modal, .box ψ => ψ.polVars pol
      | .conditional, .cond ψ χ => ψ.polVars pol.dual ∪ χ.polVars pol := by cases φ <;> rfl
lemma polFree_def (pol : Polarity) (p : α) (φ : Form α k) :
    φ.PolFree pol p = (p ∉ φ.polVars pol) := rfl
lemma varFree_def (p : α) (φ : Form α k) : φ.VarFree p = (p ∉ φ.vars) := rfl
/-- `φ.PolFree pol p` unfolds to `p ∉ φ.polVars pol`. -/
theorem polFree_iff_not_mem {pol : Polarity} {p : α} {φ : Form α k} :
    φ.PolFree pol p ↔ p ∉ φ.polVars pol := Iff.rfl
/-- `φ.VarFree p` unfolds to `p ∉ φ.vars`. -/
theorem varFree_iff_not_mem {p : α} {φ : Form α k} : φ.VarFree p ↔ p ∉ φ.vars := Iff.rfl

private lemma union_or_rearrange {p q r s : Prop} :
    ((p ∨ q) ∨ (r ∨ s)) ↔ ((p ∨ r) ∨ (q ∨ s)) :=
  ⟨by rintro ((h | h) | (h | h)); exacts [Or.inl (Or.inl h), Or.inr (Or.inl h),
      Or.inl (Or.inr h), Or.inr (Or.inr h)],
   by rintro ((h | h) | (h | h)); exacts [Or.inl (Or.inl h), Or.inr (Or.inl h),
      Or.inl (Or.inr h), Or.inr (Or.inr h)]⟩

private lemma vars_swap_union_aux {p q r s : Prop} :
    ((q ∨ r) ∨ (p ∨ s)) ↔ ((p ∨ q) ∨ (r ∨ s)) :=
  ⟨by rintro ((h | h) | (h | h)); exacts [Or.inl (Or.inr h), Or.inr (Or.inl h),
      Or.inl (Or.inl h), Or.inr (Or.inr h)],
   by rintro ((h | h) | (h | h)); exacts [Or.inr (Or.inl h), Or.inl (Or.inl h),
      Or.inl (Or.inr h), Or.inr (Or.inr h)]⟩

@[simp, grind =] theorem polVars_pos (φ : Form α k) : φ.polVars .pos = φ.posVars := rfl
@[simp, grind =] theorem polVars_neg (φ : Form α k) : φ.polVars .neg = φ.negVars := rfl
@[simp, grind =] theorem posVars_atom (a : α) : (.atom a : Form α k).posVars = {a} := rfl
@[simp, grind =] theorem negVars_atom (a : α) : (.atom a : Form α k).negVars = ∅ := rfl
@[simp, grind =] theorem polVars_atom (pol : Polarity) (a : α) :
    (.atom a : Form α k).polVars pol = match pol with | .pos => {a} | .neg => ∅ := rfl
@[simp, grind =] theorem vars_atom (a : α) : (.atom a : Form α k).vars = {a} := by simp [vars_def]
@[simp, grind =] theorem posVars_bot : (.bot : Form α k).posVars = ∅ := rfl
@[simp, grind =] theorem negVars_bot : (.bot : Form α k).negVars = ∅ := rfl
@[simp, grind =] theorem polVars_bot (pol : Polarity) : (.bot : Form α k).polVars pol = ∅ := rfl
@[simp, grind =] theorem vars_bot : (.bot : Form α k).vars = ∅ := by simp [vars_def]
@[simp, grind =] theorem posVars_and (φ ψ : Form α k) :
    (φ.and ψ).posVars = φ.posVars ∪ ψ.posVars := rfl
@[simp, grind =] theorem negVars_and (φ ψ : Form α k) :
    (φ.and ψ).negVars = φ.negVars ∪ ψ.negVars := rfl
@[simp, grind =] theorem polVars_and (pol : Polarity) (φ ψ : Form α k) :
    (φ.and ψ).polVars pol = φ.polVars pol ∪ ψ.polVars pol := rfl
@[simp, grind =] theorem vars_and (φ ψ : Form α k) : (φ.and ψ).vars = φ.vars ∪ ψ.vars := by
  ext a; simp only [vars_def, posVars_and, negVars_and, Set.mem_union]; exact union_or_rearrange
@[simp, grind =] theorem posVars_or (φ ψ : Form α k) :
    (φ.or ψ).posVars = φ.posVars ∪ ψ.posVars := rfl
@[simp, grind =] theorem negVars_or (φ ψ : Form α k) :
    (φ.or ψ).negVars = φ.negVars ∪ ψ.negVars := rfl
@[simp, grind =] theorem polVars_or (pol : Polarity) (φ ψ : Form α k) :
    (φ.or ψ).polVars pol = φ.polVars pol ∪ ψ.polVars pol := rfl
@[simp, grind =] theorem vars_or (φ ψ : Form α k) : (φ.or ψ).vars = φ.vars ∪ ψ.vars := by
  ext a; simp only [vars_def, posVars_or, negVars_or, Set.mem_union]; exact union_or_rearrange
@[simp, grind =] theorem posVars_imp (φ ψ : Form α k) :
    (φ.imp ψ).posVars = φ.negVars ∪ ψ.posVars := rfl
@[simp, grind =] theorem negVars_imp (φ ψ : Form α k) :
    (φ.imp ψ).negVars = φ.posVars ∪ ψ.negVars := rfl
@[simp, grind =] theorem polVars_imp (pol : Polarity) (φ ψ : Form α k) :
    (φ.imp ψ).polVars pol = φ.polVars pol.dual ∪ ψ.polVars pol := rfl
@[simp, grind =] theorem vars_imp (φ ψ : Form α k) : (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by
  ext a; simp only [vars_def, posVars_imp, negVars_imp, Set.mem_union]; exact vars_swap_union_aux
@[simp, grind =] theorem posVars_box (φ : Form α .modal) : φ.box.posVars = φ.posVars := rfl
@[simp, grind =] theorem negVars_box (φ : Form α .modal) : φ.box.negVars = φ.negVars := rfl
@[simp, grind =] theorem polVars_box (pol : Polarity) (φ : Form α .modal) :
    φ.box.polVars pol = φ.polVars pol := rfl
@[simp, grind =] theorem vars_box (φ : Form α .modal) : φ.box.vars = φ.vars := rfl
@[simp, grind =] theorem posVars_cond (φ ψ : Form α .conditional) :
    (φ.cond ψ).posVars = φ.negVars ∪ ψ.posVars := rfl
@[simp, grind =] theorem negVars_cond (φ ψ : Form α .conditional) :
    (φ.cond ψ).negVars = φ.posVars ∪ ψ.negVars := rfl
@[simp, grind =] theorem polVars_cond (pol : Polarity) (φ ψ : Form α .conditional) :
    (φ.cond ψ).polVars pol = φ.polVars pol.dual ∪ ψ.polVars pol := rfl
@[simp, grind =] theorem vars_cond (φ ψ : Form α .conditional) :
    (φ.cond ψ).vars = φ.vars ∪ ψ.vars := by
  ext a; simp only [vars_def, posVars_cond, negVars_cond, Set.mem_union]; exact vars_swap_union_aux
@[simp, grind =] theorem posVars_top : (top : Form α k).posVars = ∅ := by simp [top_def]
@[simp, grind =] theorem negVars_top : (top : Form α k).negVars = ∅ := by simp [top_def]
@[simp, grind =] theorem polVars_top (pol : Polarity) : (top : Form α k).polVars pol = ∅ := by
  simp [top_def]
@[simp, grind =] theorem vars_top : (top : Form α k).vars = ∅ := by simp [vars_def]
@[simp, grind =] theorem posVars_neg (φ : Form α k) : φ.neg.posVars = φ.negVars := by
  simp [neg_def]
@[simp, grind =] theorem negVars_neg (φ : Form α k) : φ.neg.negVars = φ.posVars := by
  simp [neg_def]
@[simp, grind =] theorem polVars_neg_form (pol : Polarity) (φ : Form α k) :
    φ.neg.polVars pol = φ.polVars pol.dual := by simp [neg_def]
@[simp, grind =] theorem vars_neg (φ : Form α k) : φ.neg.vars = φ.vars := by simp [neg_def]
@[simp, grind =] theorem posVars_iff (φ ψ : Form α k) : (φ.iff ψ).posVars = φ.vars ∪ ψ.vars := by
  ext a; simp only [iff_def, posVars_and, posVars_imp, vars_def, Set.mem_union]
  constructor <;> rintro ((h | h) | (h | h)) <;> simp [h]
@[simp, grind =] theorem negVars_iff (φ ψ : Form α k) : (φ.iff ψ).negVars = φ.vars ∪ ψ.vars := by
  ext a; simp only [iff_def, negVars_and, negVars_imp, vars_def, Set.mem_union]
  constructor <;> rintro ((h | h) | (h | h)) <;> simp [h]
@[simp, grind =] theorem polVars_iff (pol : Polarity) (φ ψ : Form α k) :
    (φ.iff ψ).polVars pol = φ.vars ∪ ψ.vars := by cases pol <;> simp
@[simp, grind =] theorem vars_iff (φ ψ : Form α k) : (φ.iff ψ).vars = φ.vars ∪ ψ.vars := by
  simp [iff_def]

private lemma mem_union_exists_iff {s : Set α} {φ : Form α k} {l : List (Form α k)}
    {f : Form α k → Set α} (hs : s = {a | ∃ ψ ∈ l, a ∈ f ψ}) (a : α) :
    a ∈ f φ ∪ s ↔ ∃ ψ ∈ φ :: l, a ∈ f ψ := by
  subst hs; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
  exact ⟨by rintro (ha | ⟨ψ, hψ, ha⟩); exacts [⟨φ, Or.inl rfl, ha⟩, ⟨ψ, Or.inr hψ, ha⟩],
    by rintro ⟨ψ, rfl | hψ, ha⟩; exacts [Or.inl ha, Or.inr ⟨ψ, hψ, ha⟩]⟩

@[simp, grind =] theorem polVars_conjList (pol : Polarity) (l : List (Form α k)) :
    (conjList l).polVars pol = {a | ∃ φ ∈ l, a ∈ φ.polVars pol} := by
  induction l with | nil => ext a; simp | cons φ tl ih => ext a; exact mem_union_exists_iff ih a
@[simp, grind =] theorem posVars_conjList (l : List (Form α k)) :
    (conjList l).posVars = {a | ∃ φ ∈ l, a ∈ φ.posVars} := by
  have h := polVars_conjList .pos l; simpa only [polVars_pos] using h
@[simp, grind =] theorem negVars_conjList (l : List (Form α k)) :
    (conjList l).negVars = {a | ∃ φ ∈ l, a ∈ φ.negVars} := by
  have h := polVars_conjList .neg l; simpa only [polVars_neg] using h
@[simp, grind =] theorem vars_conjList (l : List (Form α k)) :
    (conjList l).vars = {a | ∃ φ ∈ l, a ∈ φ.vars} := by
  ext a; simp only [vars_def, posVars_conjList, negVars_conjList, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨by rintro (⟨φ, hφ, ha⟩ | ⟨φ, hφ, ha⟩); exacts [⟨φ, hφ, Or.inl ha⟩, ⟨φ, hφ, Or.inr ha⟩],
    by rintro ⟨φ, hφ, ha | ha⟩; exacts [Or.inl ⟨φ, hφ, ha⟩, Or.inr ⟨φ, hφ, ha⟩]⟩

@[simp, grind =] theorem polVars_disjList (pol : Polarity) (l : List (Form α k)) :
    (disjList l).polVars pol = {a | ∃ φ ∈ l, a ∈ φ.polVars pol} := by
  induction l with | nil => ext a; simp | cons φ tl ih => ext a; exact mem_union_exists_iff ih a
@[simp, grind =] theorem posVars_disjList (l : List (Form α k)) :
    (disjList l).posVars = {a | ∃ φ ∈ l, a ∈ φ.posVars} := by
  have h := polVars_disjList .pos l; simpa only [polVars_pos] using h
@[simp, grind =] theorem negVars_disjList (l : List (Form α k)) :
    (disjList l).negVars = {a | ∃ φ ∈ l, a ∈ φ.negVars} := by
  have h := polVars_disjList .neg l; simpa only [polVars_neg] using h
@[simp, grind =] theorem vars_disjList (l : List (Form α k)) :
    (disjList l).vars = {a | ∃ φ ∈ l, a ∈ φ.vars} := by
  ext a; simp only [vars_def, posVars_disjList, negVars_disjList, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨by rintro (⟨φ, hφ, ha⟩ | ⟨φ, hφ, ha⟩); exacts [⟨φ, hφ, Or.inl ha⟩, ⟨φ, hφ, Or.inr ha⟩],
    by rintro ⟨φ, hφ, ha | ha⟩; exacts [Or.inl ⟨φ, hφ, ha⟩, Or.inr ⟨φ, hφ, ha⟩]⟩

/-- Polarity-indexed variables are contained in the total variable set `φ.vars`. -/
theorem polVars_subset_vars {pol : Polarity} {φ : Form α k} : φ.polVars pol ⊆ φ.vars := by
  cases pol with | pos => exact fun _ ha ↦ Or.inl ha | neg => exact fun _ ha ↦ Or.inr ha

/-- A formula is $p$-free iff it is both $p^+$-free and $p^-$-free. -/
theorem varFree_iff_polFree {p : α} {φ : Form α k} :
    φ.VarFree p ↔ φ.PolFree .pos p ∧ φ.PolFree .neg p := by simp [VarFree, PolFree, vars_def]

@[simp, grind =] theorem polFree_atom_iff {pol : Polarity} {p a : α} :
    (.atom a : Form α k).PolFree pol p ↔ (pol = .pos → p ≠ a) := by cases pol <;> simp [PolFree]
@[simp] theorem polFree_bot (pol : Polarity) (p : α) : (.bot : Form α k).PolFree pol p := by
  simp [PolFree]
@[simp, grind =] theorem polFree_and_iff {pol : Polarity} {p : α} {φ ψ : Form α k} :
    (φ.and ψ).PolFree pol p ↔ φ.PolFree pol p ∧ ψ.PolFree pol p := by simp [PolFree]
@[simp, grind =] theorem polFree_or_iff {pol : Polarity} {p : α} {φ ψ : Form α k} :
    (φ.or ψ).PolFree pol p ↔ φ.PolFree pol p ∧ ψ.PolFree pol p := by simp [PolFree]
@[simp, grind =] theorem polFree_imp_iff {pol : Polarity} {p : α} {φ ψ : Form α k} :
    (φ.imp ψ).PolFree pol p ↔ φ.PolFree pol.dual p ∧ ψ.PolFree pol p := by simp [PolFree]
@[simp, grind =] theorem polFree_box_iff {pol : Polarity} {p : α} {φ : Form α .modal} :
    φ.box.PolFree pol p ↔ φ.PolFree pol p := by simp [PolFree]
@[simp, grind =] theorem polFree_cond_iff {pol : Polarity} {p : α} {φ ψ : Form α .conditional} :
    (φ.cond ψ).PolFree pol p ↔ φ.PolFree pol.dual p ∧ ψ.PolFree pol p := by simp [PolFree]
@[simp] theorem polFree_top (pol : Polarity) (p : α) : (top : Form α k).PolFree pol p := by
  simp [PolFree]
@[simp, grind =] theorem polFree_neg_iff {pol : Polarity} {p : α} {φ : Form α k} :
    φ.neg.PolFree pol p ↔ φ.PolFree pol.dual p := by simp [PolFree]
@[simp, grind =] theorem polFree_iff_iff {pol : Polarity} {p : α} {φ ψ : Form α k} :
    (φ.iff ψ).PolFree pol p ↔ φ.VarFree p ∧ ψ.VarFree p := by simp [PolFree, VarFree]
@[simp, grind =] theorem polFree_conjList_iff {pol : Polarity} {p : α} {l : List (Form α k)} :
    (conjList l).PolFree pol p ↔ ∀ φ ∈ l, φ.PolFree pol p := by simp [PolFree]
@[simp, grind =] theorem polFree_disjList_iff {pol : Polarity} {p : α} {l : List (Form α k)} :
    (disjList l).PolFree pol p ↔ ∀ φ ∈ l, φ.PolFree pol p := by simp [PolFree]

@[simp, grind =] theorem varFree_atom_iff {p a : α} : (.atom a : Form α k).VarFree p ↔ p ≠ a := by
  simp [VarFree]
@[simp] theorem varFree_bot (p : α) : (.bot : Form α k).VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_and_iff {p : α} {φ ψ : Form α k} :
    (φ.and ψ).VarFree p ↔ φ.VarFree p ∧ ψ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_or_iff {p : α} {φ ψ : Form α k} :
    (φ.or ψ).VarFree p ↔ φ.VarFree p ∧ ψ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_imp_iff {p : α} {φ ψ : Form α k} :
    (φ.imp ψ).VarFree p ↔ φ.VarFree p ∧ ψ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_box_iff {p : α} {φ : Form α .modal} :
    φ.box.VarFree p ↔ φ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_cond_iff {p : α} {φ ψ : Form α .conditional} :
    (φ.cond ψ).VarFree p ↔ φ.VarFree p ∧ ψ.VarFree p := by simp [VarFree]
@[simp] theorem varFree_top (p : α) : (top : Form α k).VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_neg_iff {p : α} {φ : Form α k} :
    φ.neg.VarFree p ↔ φ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_iff_iff {p : α} {φ ψ : Form α k} :
    (φ.iff ψ).VarFree p ↔ φ.VarFree p ∧ ψ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_conjList_iff {p : α} {l : List (Form α k)} :
    (conjList l).VarFree p ↔ ∀ φ ∈ l, φ.VarFree p := by simp [VarFree]
@[simp, grind =] theorem varFree_disjList_iff {p : α} {l : List (Form α k)} :
    (disjList l).VarFree p ↔ ∀ φ ∈ l, φ.VarFree p := by simp [VarFree]

/-- List of variable occurrences with polarity `pol` in `φ` (possibly with duplicates). -/
def polVarList (pol : Polarity) : {k : LogicKind} → Form α k → List α
  | _, .atom a => match pol with | .pos => [a] | .neg => []
  | _, .bot => []
  | _, .and φ ψ => φ.polVarList pol ++ ψ.polVarList pol
  | _, .or φ ψ => φ.polVarList pol ++ ψ.polVarList pol
  | _, .imp φ ψ => φ.polVarList pol.dual ++ ψ.polVarList pol
  | .modal, .box φ => φ.polVarList pol
  | .conditional, .cond φ ψ => φ.polVarList pol.dual ++ ψ.polVarList pol

/-- List of positive variable occurrences in `φ`. -/
def posVarList (φ : Form α k) : List α := φ.polVarList .pos
/-- List of negative variable occurrences in `φ`. -/
def negVarList (φ : Form α k) : List α := φ.polVarList .neg

lemma polVarList_def (pol : Polarity) (φ : Form α k) :
    φ.polVarList pol = match k, φ with
      | _, .atom a => match pol with | .pos => [a] | .neg => []
      | _, .bot => []
      | _, .and ψ χ => ψ.polVarList pol ++ χ.polVarList pol
      | _, .or ψ χ => ψ.polVarList pol ++ χ.polVarList pol
      | _, .imp ψ χ => ψ.polVarList pol.dual ++ χ.polVarList pol
      | .modal, .box ψ => ψ.polVarList pol
      | .conditional, .cond ψ χ => ψ.polVarList pol.dual ++ χ.polVarList pol := by
  cases φ <;> rfl
lemma posVarList_def (φ : Form α k) : φ.posVarList = φ.polVarList .pos := rfl
lemma negVarList_def (φ : Form α k) : φ.negVarList = φ.polVarList .neg := rfl

/-- An atom belongs to `φ.polVarList pol` if and only if it belongs to `φ.polVars pol`. -/
theorem mem_polVarList_iff {pol : Polarity} {a : α} {φ : Form α k} :
    a ∈ φ.polVarList pol ↔ a ∈ φ.polVars pol := by
  induction φ generalizing pol with
  | atom b => cases pol <;> simp [polVarList]
  | bot => simp [polVarList]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | cond _ _ ih₁ ih₂ =>
    simp [polVarList, ih₁, ih₂]
  | box _ ih => simp [polVarList, ih]

/-- An atom belongs to `φ.posVarList` if and only if it belongs to `φ.posVars`. -/
theorem mem_posVarList_iff {a : α} {φ : Form α k} : a ∈ φ.posVarList ↔ a ∈ φ.posVars :=
  mem_polVarList_iff
/-- An atom belongs to `φ.negVarList` if and only if it belongs to `φ.negVars`. -/
theorem mem_negVarList_iff {a : α} {φ : Form α k} : a ∈ φ.negVarList ↔ a ∈ φ.negVars :=
  mem_polVarList_iff

end Variables

/-! ### Substitutions -/

section Substitutions

/-- Simultaneous substitution $\varphi[\sigma]$ replacing each atom `a : α` with
`σ a : Form β k`. -/
def subst {α : Type u} {β : Type v} : {k : LogicKind} → (α → Form β k) → Form α k → Form β k
  | _, σ, .atom a => σ a | _, _, .bot => .bot
  | _, σ, .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | _, σ, .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | _, σ, .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .modal, σ, .box φ => .box (φ.subst σ)
  | .conditional, σ, .cond φ ψ => .cond (φ.subst σ) (ψ.subst σ)

lemma subst_def {α : Type u} {β : Type v} {k : LogicKind} (σ : α → Form β k) (φ : Form α k) :
    φ.subst σ = match k, φ with
      | _, .atom a => σ a | _, .bot => .bot
      | _, .and ψ χ => .and (ψ.subst σ) (χ.subst σ)
      | _, .or ψ χ => .or (ψ.subst σ) (χ.subst σ)
      | _, .imp ψ χ => .imp (ψ.subst σ) (χ.subst σ)
      | .modal, .box ψ => .box (ψ.subst σ)
      | .conditional, .cond ψ χ => .cond (ψ.subst σ) (χ.subst σ) := by cases φ <;> rfl

variable {α : Type u} {β : Type v} {γ : Type w} {k : LogicKind}

@[simp, grind =] theorem subst_atom (σ : α → Form β k) (a : α) :
    (.atom a : Form α k).subst σ = σ a := rfl
@[simp, grind =] theorem subst_bot (σ : α → Form β k) : (.bot : Form α k).subst σ = .bot := rfl
@[simp, grind =] theorem subst_and (σ : α → Form β k) (φ ψ : Form α k) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_or (σ : α → Form β k) (φ ψ : Form α k) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_imp (σ : α → Form β k) (φ ψ : Form α k) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_box (σ : α → Form β .modal) (φ : Form α .modal) :
    φ.box.subst σ = (φ.subst σ).box := rfl
@[simp, grind =] theorem subst_cond (σ : α → Form β .conditional) (φ ψ : Form α .conditional) :
    (φ.cond ψ).subst σ = (φ.subst σ).cond (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_top (σ : α → Form β k) : (top : Form α k).subst σ = top := rfl
@[simp, grind =] theorem subst_neg (σ : α → Form β k) (φ : Form α k) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl
@[simp, grind =] theorem subst_iff (σ : α → Form β k) (φ ψ : Form α k) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_conjList (σ : α → Form β k) (l : List (Form α k)) :
    (conjList l).subst σ = conjList (l.map (subst σ)) := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
@[simp, grind =] theorem subst_disjList (σ : α → Form β k) (l : List (Form α k)) :
    (disjList l).subst σ = disjList (l.map (subst σ)) := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
@[simp, grind =] theorem subst_atom_id (φ : Form α k) : φ.subst Form.atom = φ := by
  induction φ <;> simp_all
@[simp, grind =] theorem subst_comp (σ : α → Form β k) (τ : β → Form γ k) (φ : Form α k) :
    (φ.subst σ).subst τ = φ.subst (fun a ↦ (σ a).subst τ) := by induction φ <;> simp_all

/-- Two substitutions agreeing on `φ.vars` yield the same formula. -/
theorem subst_congr {σ₁ σ₂ : α → Form β k} {φ : Form α k}
    (h : ∀ a ∈ φ.vars, σ₁ a = σ₂ a) : φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | atom a => exact h a (by simp)
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | cond _ _ ih₁ ih₂ =>
    simp only [vars_and, vars_or, vars_imp, vars_cond, Set.mem_union] at h
    simp [ih₁ (fun a ha ↦ h a (Or.inl ha)), ih₂ (fun a ha ↦ h a (Or.inr ha))]
  | box _ ih => simp [ih h]

/-- Single-variable substitution $\varphi[p \mapsto \chi]$ replacing atom `p` with `χ`. -/
noncomputable def substOne (φ : Form α k) (p : α) (χ : Form α k) : Form α k :=
  φ.subst (fun a ↦ by classical exact if a = p then χ else .atom a)

lemma substOne_def (φ : Form α k) (p : α) (χ : Form α k) :
    φ.substOne p χ = φ.subst (fun a ↦ by classical exact if a = p then χ else .atom a) := rfl

@[simp, grind =] theorem substOne_atom_self (p : α) (χ : Form α k) :
    (.atom p : Form α k).substOne p χ = χ := by classical simp [substOne_def]
@[simp] theorem substOne_atom_ne {p a : α} (h : a ≠ p) (χ : Form α k) :
    (.atom a : Form α k).substOne p χ = .atom a := by classical simp [substOne_def, h]
@[simp, grind =] theorem substOne_bot (p : α) (χ : Form α k) :
    (.bot : Form α k).substOne p χ = .bot := rfl
@[simp, grind =] theorem substOne_and (p : α) (χ φ ψ : Form α k) :
    (φ.and ψ).substOne p χ = (φ.substOne p χ).and (ψ.substOne p χ) := rfl
@[simp, grind =] theorem substOne_or (p : α) (χ φ ψ : Form α k) :
    (φ.or ψ).substOne p χ = (φ.substOne p χ).or (ψ.substOne p χ) := rfl
@[simp, grind =] theorem substOne_imp (p : α) (χ φ ψ : Form α k) :
    (φ.imp ψ).substOne p χ = (φ.substOne p χ).imp (ψ.substOne p χ) := rfl
@[simp, grind =] theorem substOne_box (p : α) (χ : Form α .modal) (φ : Form α .modal) :
    φ.box.substOne p χ = (φ.substOne p χ).box := rfl
@[simp, grind =] theorem substOne_cond (p : α) (χ φ ψ : Form α .conditional) :
    (φ.cond ψ).substOne p χ = (φ.substOne p χ).cond (ψ.substOne p χ) := rfl
@[simp, grind =] theorem substOne_top (p : α) (χ : Form α k) :
    (top : Form α k).substOne p χ = top := rfl
@[simp, grind =] theorem substOne_neg (p : α) (χ φ : Form α k) :
    φ.neg.substOne p χ = (φ.substOne p χ).neg := rfl
@[simp, grind =] theorem substOne_iff (p : α) (χ φ ψ : Form α k) :
    (φ.iff ψ).substOne p χ = (φ.substOne p χ).iff (ψ.substOne p χ) := rfl
@[simp, grind =] theorem substOne_conjList (p : α) (χ : Form α k) (l : List (Form α k)) :
    (conjList l).substOne p χ = conjList (l.map (fun φ ↦ φ.substOne p χ)) := by
  simp [substOne_def]
@[simp, grind =] theorem substOne_disjList (p : α) (χ : Form α k) (l : List (Form α k)) :
    (disjList l).substOne p χ = disjList (l.map (fun φ ↦ φ.substOne p χ)) := by
  simp [substOne_def]

/-- Substituting a variable `p` that does not occur in `φ` leaves `φ` unchanged. -/
theorem substOne_of_varFree {φ : Form α k} {p : α} (h : φ.VarFree p) (χ : Form α k) :
    φ.substOne p χ = φ := by
  classical
  have hcongr : φ.subst (fun a ↦ if a = p then χ else .atom a) = φ.subst Form.atom :=
    subst_congr fun a ha ↦ by simp [show a ≠ p from fun hap ↦ h (hap ▸ ha)]
  simpa [substOne_def] using hcongr

/-- Substituting `p` by `.atom p` leaves every formula unchanged. -/
@[simp] theorem substOne_self (p : α) (φ : Form α k) : φ.substOne p (.atom p) = φ := by
  classical
  have hcongr : φ.subst (fun a ↦ if a = p then .atom p else .atom a) = φ.subst Form.atom :=
    subst_congr fun a _ ↦ by split_ifs with h <;> simp [h]
  simpa [substOne_def] using hcongr

/-- Exact description of variables occurring in a substituted formula `φ.subst σ`. -/
theorem vars_subst (φ : Form α k) (σ : α → Form β k) :
    (φ.subst σ).vars = {b | ∃ a ∈ φ.vars, b ∈ (σ a).vars} := by
  induction φ with
  | atom a => ext b; simp
  | bot => ext b; simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | cond _ _ ih₁ ih₂ =>
    ext b; simp only [subst_and, subst_or, subst_imp, subst_cond, vars_and, vars_or, vars_imp,
      vars_cond, ih₁, ih₂, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨by rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩); exacts [⟨a, Or.inl ha, hb⟩, ⟨a, Or.inr ha, hb⟩],
      by rintro ⟨a, ha | ha, hb⟩; exacts [Or.inl ⟨a, ha, hb⟩, Or.inr ⟨a, ha, hb⟩]⟩
  | box _ ih => simp [ih]

/-- If `(σ a).vars ⊆ s` for all `a ∈ φ.vars`, then `(φ.subst σ).vars ⊆ s`. -/
theorem vars_subst_subset {φ : Form α k} {σ : α → Form β k} {s : Set β}
    (h : ∀ a ∈ φ.vars, (σ a).vars ⊆ s) : (φ.subst σ).vars ⊆ s := by
  intro b hb; rw [vars_subst] at hb; obtain ⟨a, ha, hba⟩ := hb; exact h a ha hba

/-- Variables of `φ.substOne p χ` lie in `(φ.vars \ {p}) ∪ χ.vars`. -/
theorem vars_substOne_subset (φ : Form α k) (p : α) (χ : Form α k) :
    (φ.substOne p χ).vars ⊆ (φ.vars \ {p}) ∪ χ.vars := by
  classical
  apply vars_subst_subset
  intro a ha b hb
  by_cases hap : a = p
  · subst hap; exact Or.inr (by simpa using hb)
  · simp only [hap, ↓reduceIte, vars_atom, Set.mem_singleton_iff] at hb
    subst hb; exact Or.inl ⟨ha, hap⟩

end Substitutions

/-! ### Classical Tautologies and Logics -/

section Tautologies

/-- Propositional Boolean valuation treating modal and conditional subformulas via an oracle
`vNonProp : Form α k → Bool`. -/
def evalProp {α : Type u} {k : LogicKind} (vAtom : α → Bool) (vNonProp : Form α k → Bool) :
    Form α k → Bool
  | .atom a => vAtom a | .bot => false
  | .and φ ψ => φ.evalProp vAtom vNonProp && ψ.evalProp vAtom vNonProp
  | .or φ ψ => φ.evalProp vAtom vNonProp || ψ.evalProp vAtom vNonProp
  | .imp φ ψ => !(φ.evalProp vAtom vNonProp) || ψ.evalProp vAtom vNonProp
  | .box φ => vNonProp (.box φ) | .cond φ ψ => vNonProp (.cond φ ψ)

lemma evalProp_def {α : Type u} {k : LogicKind} (vAtom : α → Bool)
    (vNonProp : Form α k → Bool) (φ : Form α k) :
    φ.evalProp vAtom vNonProp = match k, φ with
      | _, .atom a => vAtom a | _, .bot => false
      | _, .and ψ χ => ψ.evalProp vAtom vNonProp && χ.evalProp vAtom vNonProp
      | _, .or ψ χ => ψ.evalProp vAtom vNonProp || χ.evalProp vAtom vNonProp
      | _, .imp ψ χ => !(ψ.evalProp vAtom vNonProp) || χ.evalProp vAtom vNonProp
      | .modal, .box ψ => vNonProp (.box ψ)
      | .conditional, .cond ψ χ => vNonProp (.cond ψ χ) := by cases φ <;> rfl

variable {α : Type u} {β : Type v} {k : LogicKind}

@[simp, grind =] theorem evalProp_atom (vAtom : α → Bool) (vNonProp : Form α k → Bool) (a : α) :
    (.atom a : Form α k).evalProp vAtom vNonProp = vAtom a := rfl
@[simp, grind =] theorem evalProp_bot (vAtom : α → Bool) (vNonProp : Form α k → Bool) :
    (.bot : Form α k).evalProp vAtom vNonProp = false := rfl
@[simp, grind =] theorem evalProp_and (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (φ ψ : Form α k) : (φ.and ψ).evalProp vAtom vNonProp =
      (φ.evalProp vAtom vNonProp && ψ.evalProp vAtom vNonProp) := rfl
@[simp, grind =] theorem evalProp_or (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (φ ψ : Form α k) : (φ.or ψ).evalProp vAtom vNonProp =
      (φ.evalProp vAtom vNonProp || ψ.evalProp vAtom vNonProp) := rfl
@[simp, grind =] theorem evalProp_imp (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (φ ψ : Form α k) : (φ.imp ψ).evalProp vAtom vNonProp =
      (!(φ.evalProp vAtom vNonProp) || ψ.evalProp vAtom vNonProp) := rfl
@[simp, grind =] theorem evalProp_box (vAtom : α → Bool) (vNonProp : Form α .modal → Bool)
    (φ : Form α .modal) : φ.box.evalProp vAtom vNonProp = vNonProp φ.box := rfl
@[simp, grind =] theorem evalProp_cond (vAtom : α → Bool) (vNonProp : Form α .conditional → Bool)
    (φ ψ : Form α .conditional) : (φ.cond ψ).evalProp vAtom vNonProp = vNonProp (φ.cond ψ) := rfl
@[simp, grind =] theorem evalProp_top (vAtom : α → Bool) (vNonProp : Form α k → Bool) :
    (top : Form α k).evalProp vAtom vNonProp = true := rfl
@[simp, grind =] theorem evalProp_neg (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (φ : Form α k) : φ.neg.evalProp vAtom vNonProp = !(φ.evalProp vAtom vNonProp) := by
  simp [neg_def]
@[simp, grind =] theorem evalProp_iff (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (φ ψ : Form α k) : (φ.iff ψ).evalProp vAtom vNonProp =
      (φ.evalProp vAtom vNonProp == ψ.evalProp vAtom vNonProp) := by
  simp only [iff_def, evalProp_and, evalProp_imp]
  cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
@[simp, grind =] theorem evalProp_conjList (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (l : List (Form α k)) :
    (conjList l).evalProp vAtom vNonProp = l.all (fun φ ↦ φ.evalProp vAtom vNonProp) := by
  induction l with | nil => rfl | cons φ tl ih => simp [ih]
@[simp, grind =] theorem evalProp_disjList (vAtom : α → Bool) (vNonProp : Form α k → Bool)
    (l : List (Form α k)) :
    (disjList l).evalProp vAtom vNonProp = l.any (fun φ ↦ φ.evalProp vAtom vNonProp) := by
  induction l with | nil => rfl | cons φ tl ih => simp [ih]

private theorem evalProp_subst (wAtom : β → Bool) (wNonProp : Form β k → Bool)
    (σ : α → Form β k) (φ : Form α k) :
    (φ.subst σ).evalProp wAtom wNonProp =
      φ.evalProp (fun a ↦ (σ a).evalProp wAtom wNonProp) (fun χ ↦ wNonProp (χ.subst σ)) := by
  induction φ <;> simp [*]

/-- `φ` is a classical propositional tautology ($\varphi \in \mathsf{CPC}$). -/
def IsTautology (φ : Form α k) : Prop :=
  ∀ (vAtom : α → Bool) (vNonProp : Form α k → Bool), φ.evalProp vAtom vNonProp = true

lemma isTautology_def (φ : Form α k) :
    φ.IsTautology =
      (∀ (vAtom : α → Bool) (vNonProp : Form α k → Bool), φ.evalProp vAtom vNonProp = true) := rfl
theorem isTautology_iff (φ : Form α k) :
    φ.IsTautology ↔
      ∀ (vAtom : α → Bool) (vNonProp : Form α k → Bool), φ.evalProp vAtom vNonProp = true :=
  Iff.rfl

namespace IsTautology

/-- Classical tautologies are closed under arbitrary formula substitutions. -/
theorem subst {φ : Form α k} (h : φ.IsTautology) (σ : α → Form β k) :
    (φ.subst σ).IsTautology := fun wAtom wNonProp ↦ by rw [evalProp_subst]; exact h _ _

/-- Classical tautologies are closed under modus ponens. -/
theorem mp {φ ψ : Form α k} (hφ : φ.IsTautology) (himp : (φ.imp ψ).IsTautology) :
    ψ.IsTautology := fun vAtom vNonProp ↦ by
  have hb := himp vAtom vNonProp
  simp only [evalProp_imp, hφ vAtom vNonProp, Bool.not_true, Bool.false_or] at hb; exact hb

theorem imp_refl (φ : Form α k) : (φ.imp φ).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp]; cases φ.evalProp vAtom vNonProp <;> rfl
theorem bot_imp (φ : Form α k) : (Form.bot.imp φ).IsTautology := fun _ _ ↦ rfl
theorem imp_top (φ : Form α k) : (φ.imp top).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_top, Bool.or_true]
theorem imp_trans (φ ψ χ : Form α k) :
    ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp]; cases φ.evalProp vAtom vNonProp <;>
    cases ψ.evalProp vAtom vNonProp <;> cases χ.evalProp vAtom vNonProp <;> rfl
theorem imp_and_intro (χ φ ψ : Form α k) :
    ((χ.imp φ).imp ((χ.imp ψ).imp (χ.imp (φ.and ψ)))).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_and]; cases χ.evalProp vAtom vNonProp <;>
    cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem and_intro (φ ψ : Form α k) : (φ.imp (ψ.imp (φ.and ψ))).IsTautology :=
  fun vAtom vNonProp ↦ by
    simp only [evalProp_imp, evalProp_and]
    cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem and_left (φ ψ : Form α k) : ((φ.and ψ).imp φ).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_and]
  cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem and_right (φ ψ : Form α k) : ((φ.and ψ).imp ψ).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_and]
  cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem or_inl (φ ψ : Form α k) : (φ.imp (φ.or ψ)).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_or]
  cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem or_inr (φ ψ : Form α k) : (ψ.imp (φ.or ψ)).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_or]
  cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem or_elim (φ ψ χ : Form α k) :
    ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ))).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_or]; cases φ.evalProp vAtom vNonProp <;>
    cases ψ.evalProp vAtom vNonProp <;> cases χ.evalProp vAtom vNonProp <;> rfl
theorem or_of_neg_imp (φ ψ : Form α k) : ((φ.neg.imp ψ).imp (φ.or ψ)).IsTautology :=
  fun vAtom vNonProp ↦ by
    simp only [evalProp_imp, evalProp_neg, evalProp_or]
    cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem neg_imp_of_or (φ ψ : Form α k) : ((φ.or ψ).imp (φ.neg.imp ψ)).IsTautology :=
  fun vAtom vNonProp ↦ by
    simp only [evalProp_imp, evalProp_neg, evalProp_or]
    cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem iff_of_imp_and_imp (φ ψ : Form α k) :
    ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_iff]
  cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem imp_of_iff_left (φ ψ : Form α k) : ((φ.iff ψ).imp (φ.imp ψ)).IsTautology :=
  fun vAtom vNonProp ↦ by
    simp only [evalProp_imp, evalProp_iff]
    cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl
theorem imp_of_iff_right (φ ψ : Form α k) : ((φ.iff ψ).imp (ψ.imp φ)).IsTautology :=
  fun vAtom vNonProp ↦ by
    simp only [evalProp_imp, evalProp_iff]
    cases φ.evalProp vAtom vNonProp <;> cases ψ.evalProp vAtom vNonProp <;> rfl

/-- If `φ ∈ l`, then `(conjList l).imp φ` is a classical tautology. -/
theorem conjList_mem_imp {φ : Form α k} {l : List (Form α k)} (h : φ ∈ l) :
    ((conjList l).imp φ).IsTautology := fun vAtom vNonProp ↦ by
  simp only [evalProp_imp, evalProp_conjList]
  cases hall : l.all (fun ψ ↦ ψ.evalProp vAtom vNonProp) with
  | false => simp | true => rw [List.all_eq_true] at hall; simp [hall φ h]

/-- If `χ.imp φ` is a tautology for every `φ ∈ l`, then `χ.imp (conjList l)` is a tautology. -/
theorem imp_conjList {χ : Form α k} {l : List (Form α k)}
    (h : ∀ φ ∈ l, (χ.imp φ).IsTautology) : (χ.imp (conjList l)).IsTautology :=
  fun vAtom vNonProp ↦ by
    cases hχ : χ.evalProp vAtom vNonProp with
    | false => simp [hχ]
    | true =>
      simp only [evalProp_imp, hχ, Bool.not_true, Bool.false_or, evalProp_conjList,
        List.all_eq_true]
      intro φ hφ; simpa [hχ] using h φ hφ vAtom vNonProp

/-- If `φ ∈ l`, then `φ.imp (disjList l)` is a classical tautology. -/
theorem disjList_of_mem {φ : Form α k} {l : List (Form α k)} (h : φ ∈ l) :
    (φ.imp (disjList l)).IsTautology := fun vAtom vNonProp ↦ by
  cases hφ : φ.evalProp vAtom vNonProp with
  | false => simp [hφ]
  | true =>
    simp only [evalProp_imp, hφ, Bool.not_true, Bool.false_or, evalProp_disjList, List.any_eq_true]
    exact ⟨φ, h, hφ⟩

/-- If `φ.imp χ` is a tautology for every `φ ∈ l`, then `(disjList l).imp χ` is a tautology. -/
theorem disjList_elim {l : List (Form α k)} {χ : Form α k}
    (h : ∀ φ ∈ l, (φ.imp χ).IsTautology) : ((disjList l).imp χ).IsTautology :=
  fun vAtom vNonProp ↦ by
    simp only [evalProp_imp, evalProp_disjList]
    cases hany : l.any (fun φ ↦ φ.evalProp vAtom vNonProp) with
    | false => simp
    | true =>
      rw [List.any_eq_true] at hany; obtain ⟨φ, hφ, hφt⟩ := hany
      have himp := h φ hφ vAtom vNonProp; simpa [hφt] using himp

end IsTautology

end Tautologies

end Form

section Logics

variable {α : Type u} {k : LogicKind}

/-- A set `L : Set (Form α k)` is a *logic* if it contains all classical
tautologies and is closed under simultaneous substitution and modus ponens. -/
def IsLogic (L : Set (Form α k)) : Prop :=
  (∀ φ : Form α k, φ.IsTautology → φ ∈ L) ∧
  (∀ (φ : Form α k) (σ : α → Form α k), φ ∈ L → φ.subst σ ∈ L) ∧
  (∀ φ ψ : Form α k, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L)

lemma isLogic_def (L : Set (Form α k)) :
    IsLogic L = ((∀ φ : Form α k, φ.IsTautology → φ ∈ L) ∧
      (∀ (φ : Form α k) (σ : α → Form α k), φ ∈ L → φ.subst σ ∈ L) ∧
      (∀ φ ψ : Form α k, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L)) := rfl

theorem isLogic_iff {L : Set (Form α k)} :
    IsLogic L ↔ (∀ φ : Form α k, φ.IsTautology → φ ∈ L) ∧
      (∀ (φ : Form α k) (σ : α → Form α k), φ ∈ L → φ.subst σ ∈ L) ∧
      (∀ φ ψ : Form α k, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) := Iff.rfl

namespace IsLogic

theorem taut {L : Set (Form α k)} (hL : IsLogic L) {φ : Form α k} (h : φ.IsTautology) : φ ∈ L :=
  hL.1 φ h
theorem subst {L : Set (Form α k)} (hL : IsLogic L) {φ : Form α k} (h : φ ∈ L)
    (σ : α → Form α k) : φ.subst σ ∈ L := hL.2.1 φ σ h
theorem mp {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k} (hφ : φ ∈ L)
    (himp : φ.imp ψ ∈ L) : ψ ∈ L := hL.2.2 φ ψ hφ himp
theorem substOne {L : Set (Form α k)} (hL : IsLogic L) {φ : Form α k} (h : φ ∈ L)
    (p : α) (χ : Form α k) : φ.substOne p χ ∈ L := hL.subst h _
theorem top_mem {L : Set (Form α k)} (hL : IsLogic L) : (Form.top : Form α k) ∈ L :=
  hL.taut (fun _ _ ↦ rfl)
theorem imp_refl {L : Set (Form α k)} (hL : IsLogic L) (φ : Form α k) : φ.imp φ ∈ L :=
  hL.taut (Form.IsTautology.imp_refl φ)
theorem bot_imp {L : Set (Form α k)} (hL : IsLogic L) (φ : Form α k) : Form.bot.imp φ ∈ L :=
  hL.taut (Form.IsTautology.bot_imp φ)
theorem imp_top {L : Set (Form α k)} (hL : IsLogic L) (φ : Form α k) : φ.imp Form.top ∈ L :=
  hL.taut (Form.IsTautology.imp_top φ)
theorem imp_trans {L : Set (Form α k)} (hL : IsLogic L) {φ ψ χ : Form α k}
    (h₁ : φ.imp ψ ∈ L) (h₂ : ψ.imp χ ∈ L) : φ.imp χ ∈ L :=
  hL.mp h₂ (hL.mp h₁ (hL.taut (Form.IsTautology.imp_trans φ ψ χ)))
theorem imp_and_intro {L : Set (Form α k)} (hL : IsLogic L) {χ φ ψ : Form α k}
    (h₁ : χ.imp φ ∈ L) (h₂ : χ.imp ψ ∈ L) : χ.imp (φ.and ψ) ∈ L :=
  hL.mp h₂ (hL.mp h₁ (hL.taut (Form.IsTautology.imp_and_intro χ φ ψ)))
theorem and_intro {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (hφ : φ ∈ L) (hψ : ψ ∈ L) : φ.and ψ ∈ L :=
  hL.mp hψ (hL.mp hφ (hL.taut (Form.IsTautology.and_intro φ ψ)))
theorem and_left {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : φ.and ψ ∈ L) : φ ∈ L := hL.mp h (hL.taut (Form.IsTautology.and_left φ ψ))
theorem and_right {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : φ.and ψ ∈ L) : ψ ∈ L := hL.mp h (hL.taut (Form.IsTautology.and_right φ ψ))
theorem or_inl {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : φ ∈ L) : φ.or ψ ∈ L := hL.mp h (hL.taut (Form.IsTautology.or_inl φ ψ))
theorem or_inr {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : ψ ∈ L) : φ.or ψ ∈ L := hL.mp h (hL.taut (Form.IsTautology.or_inr φ ψ))
theorem or_elim {L : Set (Form α k)} (hL : IsLogic L) {φ ψ χ : Form α k}
    (h₁ : φ.imp χ ∈ L) (h₂ : ψ.imp χ ∈ L) : (φ.or ψ).imp χ ∈ L :=
  hL.mp h₂ (hL.mp h₁ (hL.taut (Form.IsTautology.or_elim φ ψ χ)))
theorem or_elim_mp {L : Set (Form α k)} (hL : IsLogic L) {φ ψ χ : Form α k}
    (h : φ.or ψ ∈ L) (h₁ : φ.imp χ ∈ L) (h₂ : ψ.imp χ ∈ L) : χ ∈ L :=
  hL.mp h (hL.or_elim h₁ h₂)
theorem iff_intro {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h₁ : φ.imp ψ ∈ L) (h₂ : ψ.imp φ ∈ L) : φ.iff ψ ∈ L :=
  hL.mp h₂ (hL.mp h₁ (hL.taut (Form.IsTautology.iff_of_imp_and_imp φ ψ)))
theorem iff_left {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : φ.iff ψ ∈ L) : φ.imp ψ ∈ L := hL.mp h (hL.taut (Form.IsTautology.imp_of_iff_left φ ψ))
theorem iff_right {L : Set (Form α k)} (hL : IsLogic L) {φ ψ : Form α k}
    (h : φ.iff ψ ∈ L) : ψ.imp φ ∈ L := hL.mp h (hL.taut (Form.IsTautology.imp_of_iff_right φ ψ))
theorem conjList_mem_imp {L : Set (Form α k)} (hL : IsLogic L) {φ : Form α k}
    {l : List (Form α k)} (h : φ ∈ l) : (Form.conjList l).imp φ ∈ L :=
  hL.taut (Form.IsTautology.conjList_mem_imp h)

/-- Introduction of `Form.conjList l ∈ L` from `φ ∈ L` for all `φ ∈ l`. -/
theorem conjList_intro {L : Set (Form α k)} (hL : IsLogic L) {l : List (Form α k)}
    (h : ∀ φ ∈ l, φ ∈ L) : Form.conjList l ∈ L := by
  induction l with
  | nil => exact hL.top_mem
  | cons φ tl ih =>
    exact hL.and_intro (h φ List.mem_cons_self) (ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)))

/-- Projection `φ ∈ L` from `Form.conjList l ∈ L` and `φ ∈ l`. -/
theorem mem_of_conjList {L : Set (Form α k)} (hL : IsLogic L) {φ : Form α k}
    {l : List (Form α k)} (hc : Form.conjList l ∈ L) (h : φ ∈ l) : φ ∈ L :=
  hL.mp hc (hL.conjList_mem_imp h)

/-- Introduction of `χ → conjList l` from `χ → φ ∈ L` for all `φ ∈ l`. -/
theorem imp_conjList {L : Set (Form α k)} (hL : IsLogic L) {χ : Form α k}
    {l : List (Form α k)} (h : ∀ φ ∈ l, χ.imp φ ∈ L) : χ.imp (Form.conjList l) ∈ L := by
  induction l with
  | nil => exact hL.imp_top χ
  | cons φ tl ih =>
    exact hL.imp_and_intro (h φ List.mem_cons_self)
      (ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)))

theorem disjList_of_mem {L : Set (Form α k)} (hL : IsLogic L) {φ : Form α k}
    {l : List (Form α k)} (h : φ ∈ l) : φ.imp (Form.disjList l) ∈ L :=
  hL.taut (Form.IsTautology.disjList_of_mem h)

/-- Elimination `(disjList l) → χ` from `φ → χ ∈ L` for all `φ ∈ l`. -/
theorem disjList_elim {L : Set (Form α k)} (hL : IsLogic L) {l : List (Form α k)}
    {χ : Form α k} (h : ∀ φ ∈ l, φ.imp χ ∈ L) : (Form.disjList l).imp χ ∈ L := by
  induction l with
  | nil => exact hL.bot_imp χ
  | cons φ tl ih =>
    exact hL.or_elim (h φ List.mem_cons_self) (ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)))

end IsLogic

end Logics

/-! ### Interpolation Properties -/

section Interpolation

variable {α : Type u} {k : LogicKind}

/-- Lyndon interpolation property (LIP, ). -/
def HasLIP (L : Set (Form α k)) : Prop :=
  ∀ φ ψ : Form α k, φ.imp ψ ∈ L →
    ∃ θ : Form α k,
      (∀ pol : Polarity, θ.polVars pol ⊆ φ.polVars pol ∩ ψ.polVars pol) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L

lemma hasLIP_def (L : Set (Form α k)) :
    HasLIP L = (∀ φ ψ : Form α k, φ.imp ψ ∈ L → ∃ θ : Form α k,
      (∀ pol : Polarity, θ.polVars pol ⊆ φ.polVars pol ∩ ψ.polVars pol) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L) := rfl

theorem hasLIP_iff {L : Set (Form α k)} :
    HasLIP L ↔ ∀ φ ψ : Form α k, φ.imp ψ ∈ L → ∃ θ : Form α k,
      (∀ pol : Polarity, θ.polVars pol ⊆ φ.polVars pol ∩ ψ.polVars pol) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L := Iff.rfl

/-- Craig interpolation property (CIP, ). -/
def HasCIP (L : Set (Form α k)) : Prop :=
  ∀ φ ψ : Form α k, φ.imp ψ ∈ L →
    ∃ θ : Form α k, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.imp θ ∈ L ∧ θ.imp ψ ∈ L

lemma hasCIP_def (L : Set (Form α k)) :
    HasCIP L = (∀ φ ψ : Form α k, φ.imp ψ ∈ L →
      ∃ θ : Form α k, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.imp θ ∈ L ∧ θ.imp ψ ∈ L) := rfl

theorem hasCIP_iff {L : Set (Form α k)} :
    HasCIP L ↔ ∀ φ ψ : Form α k, φ.imp ψ ∈ L →
      ∃ θ : Form α k, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.imp θ ∈ L ∧ θ.imp ψ ∈ L := Iff.rfl

/-- Uniform Lyndon interpolation property (ULIP, ). -/
def HasULIP (L : Set (Form α k)) : Prop :=
  ∀ (φ : Form α k) (p : α) (pol : Polarity),
    ∃ (univ ex : Form α k),
      univ.PolFree pol p ∧ (∀ d : Polarity, univ.polVars d ⊆ φ.polVars d) ∧
      univ.imp φ ∈ L ∧ (∀ ψ : Form α k, ψ.PolFree pol p → ψ.imp φ ∈ L → ψ.imp univ ∈ L) ∧
      ex.PolFree pol p ∧ (∀ d : Polarity, ex.polVars d ⊆ φ.polVars d) ∧
      φ.imp ex ∈ L ∧ (∀ ψ : Form α k, ψ.PolFree pol p → φ.imp ψ ∈ L → ex.imp ψ ∈ L)

lemma hasULIP_def (L : Set (Form α k)) :
    HasULIP L = (∀ (φ : Form α k) (p : α) (pol : Polarity), ∃ (univ ex : Form α k),
      univ.PolFree pol p ∧ (∀ d : Polarity, univ.polVars d ⊆ φ.polVars d) ∧
      univ.imp φ ∈ L ∧ (∀ ψ : Form α k, ψ.PolFree pol p → ψ.imp φ ∈ L → ψ.imp univ ∈ L) ∧
      ex.PolFree pol p ∧ (∀ d : Polarity, ex.polVars d ⊆ φ.polVars d) ∧
      φ.imp ex ∈ L ∧ (∀ ψ : Form α k, ψ.PolFree pol p → φ.imp ψ ∈ L → ex.imp ψ ∈ L)) := rfl

theorem hasULIP_iff {L : Set (Form α k)} :
    HasULIP L ↔ ∀ (φ : Form α k) (p : α) (pol : Polarity), ∃ (univ ex : Form α k),
      univ.PolFree pol p ∧ (∀ d : Polarity, univ.polVars d ⊆ φ.polVars d) ∧
      univ.imp φ ∈ L ∧ (∀ ψ : Form α k, ψ.PolFree pol p → ψ.imp φ ∈ L → ψ.imp univ ∈ L) ∧
      ex.PolFree pol p ∧ (∀ d : Polarity, ex.polVars d ⊆ φ.polVars d) ∧
      φ.imp ex ∈ L ∧ (∀ ψ : Form α k, ψ.PolFree pol p → φ.imp ψ ∈ L → ex.imp ψ ∈ L) := Iff.rfl

/-- Uniform interpolation property (UIP, ). -/
def HasUIP (L : Set (Form α k)) : Prop :=
  ∀ (φ : Form α k) (p : α),
    ∃ (univ ex : Form α k),
      univ.VarFree p ∧ univ.vars ⊆ φ.vars ∧
      univ.imp φ ∈ L ∧ (∀ ψ : Form α k, ψ.VarFree p → ψ.imp φ ∈ L → ψ.imp univ ∈ L) ∧
      ex.VarFree p ∧ ex.vars ⊆ φ.vars ∧
      φ.imp ex ∈ L ∧ (∀ ψ : Form α k, ψ.VarFree p → φ.imp ψ ∈ L → ex.imp ψ ∈ L)

lemma hasUIP_def (L : Set (Form α k)) :
    HasUIP L = (∀ (φ : Form α k) (p : α), ∃ (univ ex : Form α k),
      univ.VarFree p ∧ univ.vars ⊆ φ.vars ∧
      univ.imp φ ∈ L ∧ (∀ ψ : Form α k, ψ.VarFree p → ψ.imp φ ∈ L → ψ.imp univ ∈ L) ∧
      ex.VarFree p ∧ ex.vars ⊆ φ.vars ∧
      φ.imp ex ∈ L ∧ (∀ ψ : Form α k, ψ.VarFree p → φ.imp ψ ∈ L → ex.imp ψ ∈ L)) := rfl

theorem hasUIP_iff {L : Set (Form α k)} :
    HasUIP L ↔ ∀ (φ : Form α k) (p : α), ∃ (univ ex : Form α k),
      univ.VarFree p ∧ univ.vars ⊆ φ.vars ∧
      univ.imp φ ∈ L ∧ (∀ ψ : Form α k, ψ.VarFree p → ψ.imp φ ∈ L → ψ.imp univ ∈ L) ∧
      ex.VarFree p ∧ ex.vars ⊆ φ.vars ∧
      φ.imp ex ∈ L ∧ (∀ ψ : Form α k, ψ.VarFree p → φ.imp ψ ∈ L → ex.imp ψ ∈ L) := Iff.rfl

/-- Uniform Lyndon interpolation implies uniform interpolation for any logic `L`. -/
theorem HasULIP.hasUIP {L : Set (Form α k)} (hL : IsLogic L) (h : HasULIP L) : HasUIP L := by
  intro φ p
  obtain ⟨uNeg, _, huNegFree, huNegSub, huNegImp, huNegAdj, _, _, _, _⟩ := h φ p .neg
  obtain ⟨uPos, _, huPosFree, huPosSub, huPosImp, huPosAdj, _, _, _, _⟩ := h uNeg p .pos
  obtain ⟨_, eNeg, _, _, _, _, heNegFree, heNegSub, heNegImp, heNegAdj⟩ := h φ p .neg
  obtain ⟨_, ePos, _, _, _, _, hePosFree, hePosSub, hePosImp, hePosAdj⟩ := h eNeg p .pos
  refine ⟨uPos, ePos, ?_, ?_, hL.imp_trans huPosImp huNegImp, ?_,
    ?_, ?_, hL.imp_trans heNegImp hePosImp, ?_⟩
  · rw [Form.varFree_iff_polFree]
    exact ⟨huPosFree, fun hp ↦ huNegFree (huPosSub .neg hp)⟩
  · rintro a (ha | ha)
    · exact Or.inl (huNegSub .pos (huPosSub .pos ha))
    · exact Or.inr (huNegSub .neg (huPosSub .neg ha))
  · intro ψ hψ hψφ
    rw [Form.varFree_iff_polFree] at hψ; exact huPosAdj ψ hψ.1 (huNegAdj ψ hψ.2 hψφ)
  · rw [Form.varFree_iff_polFree]
    exact ⟨hePosFree, fun hp ↦ heNegFree (hePosSub .neg hp)⟩
  · rintro a (ha | ha)
    · exact Or.inl (heNegSub .pos (hePosSub .pos ha))
    · exact Or.inr (heNegSub .neg (hePosSub .neg ha))
  · intro ψ hψ hφψ
    rw [Form.varFree_iff_polFree] at hψ; exact hePosAdj ψ hψ.1 (heNegAdj ψ hψ.2 hφψ)

private lemma exists_polElim_of_hasULIP {L : Set (Form α k)} (hL : IsLogic L) (h : HasULIP L)
    (pol : Polarity) (l : List α) (φ ψ : Form α k) (hφψ : φ.imp ψ ∈ L) :
    ∃ θ : Form α k,
      (∀ d : Polarity, θ.polVars d ⊆ φ.polVars d) ∧
      (∀ a ∈ l, a ∉ ψ.polVars pol → θ.PolFree pol a) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L := by
  induction l with
  | nil =>
    exact ⟨φ, fun _ _ ha ↦ ha, fun _ hmem ↦ False.elim (List.not_mem_nil hmem),
      hL.imp_refl φ, hφψ⟩
  | cons a tl ih =>
    obtain ⟨θ₀, hsub₀, hfree₀, hφθ₀, hθ₀ψ⟩ := ih
    classical
    by_cases ha : a ∈ ψ.polVars pol
    · refine ⟨θ₀, hsub₀, ?_, hφθ₀, hθ₀ψ⟩
      intro b hb hnb; rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact False.elim (hnb ha)
      · exact hfree₀ b hb hnb
    · obtain ⟨_, ex, _, _, _, _, hexFree, hexSub, hθ₀ex, hexAdj⟩ := h θ₀ a pol
      refine ⟨ex, fun d b hb ↦ hsub₀ d (hexSub d hb), ?_, hL.imp_trans hφθ₀ hθ₀ex,
        hexAdj ψ ha hθ₀ψ⟩
      intro b hb hnb; rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hexFree
      · exact fun hmem ↦ hfree₀ b hb hnb (hexSub pol hmem)

/-- Uniform Lyndon interpolation implies Lyndon interpolation for any logic `L`. -/
theorem HasULIP.hasLIP {L : Set (Form α k)} (hL : IsLogic L) (h : HasULIP L) : HasLIP L := by
  intro φ ψ hφψ
  obtain ⟨θ₁, hsub₁, hfree₁, hφθ₁, hθ₁ψ⟩ :=
    exists_polElim_of_hasULIP hL h .pos φ.posVarList φ ψ hφψ
  obtain ⟨θ₂, hsub₂, hfree₂, hθ₁θ₂, hθ₂ψ⟩ :=
    exists_polElim_of_hasULIP hL h .neg θ₁.negVarList θ₁ ψ hθ₁ψ
  refine ⟨θ₂, ?_, hL.imp_trans hφθ₁ hθ₁θ₂, hθ₂ψ⟩
  intro pol a ha
  cases pol with
  | pos =>
    have ha₁ : a ∈ θ₁.posVars := hsub₂ .pos ha
    have haφ : a ∈ φ.posVars := hsub₁ .pos ha₁
    have haψ : a ∈ ψ.posVars := by
      by_contra hna; exact hfree₁ a (Form.mem_posVarList_iff.mpr haφ) hna ha₁
    exact ⟨haφ, haψ⟩
  | neg =>
    have ha₁ : a ∈ θ₁.negVars := hsub₂ .neg ha
    have haφ : a ∈ φ.negVars := hsub₁ .neg ha₁
    have haψ : a ∈ ψ.negVars := by
      by_contra hna; exact hfree₂ a (Form.mem_negVarList_iff.mpr ha₁) hna ha
    exact ⟨haφ, haψ⟩

/-- Lyndon interpolation implies Craig interpolation. -/
theorem HasLIP.hasCIP {L : Set (Form α k)} (h : HasLIP L) : HasCIP L := by
  intro φ ψ hφψ
  obtain ⟨θ, hsub, hφθ, hθψ⟩ := h φ ψ hφψ
  refine ⟨θ, ?_, hφθ, hθψ⟩
  rintro a (ha | ha)
  · obtain ⟨h₁, h₂⟩ := hsub .pos ha; exact ⟨Or.inl h₁, Or.inl h₂⟩
  · obtain ⟨h₁, h₂⟩ := hsub .neg ha; exact ⟨Or.inr h₁, Or.inr h₂⟩

private lemma exists_varElim_of_hasUIP {L : Set (Form α k)} (hL : IsLogic L) (h : HasUIP L)
    (l : List α) (φ ψ : Form α k) (hφψ : φ.imp ψ ∈ L) :
    ∃ θ : Form α k,
      θ.vars ⊆ φ.vars ∧
      (∀ a ∈ l, a ∉ ψ.vars → θ.VarFree a) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L := by
  induction l with
  | nil =>
    exact ⟨φ, fun _ ha ↦ ha, fun _ hmem ↦ False.elim (List.not_mem_nil hmem),
      hL.imp_refl φ, hφψ⟩
  | cons a tl ih =>
    obtain ⟨θ₀, hsub₀, hfree₀, hφθ₀, hθ₀ψ⟩ := ih
    classical
    by_cases ha : a ∈ ψ.vars
    · refine ⟨θ₀, hsub₀, ?_, hφθ₀, hθ₀ψ⟩
      intro b hb hnb; rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact False.elim (hnb ha)
      · exact hfree₀ b hb hnb
    · obtain ⟨_, ex, _, _, _, _, hexFree, hexSub, hθ₀ex, hexAdj⟩ := h θ₀ a
      refine ⟨ex, fun b hb ↦ hsub₀ (hexSub hb), ?_, hL.imp_trans hφθ₀ hθ₀ex,
        hexAdj ψ ha hθ₀ψ⟩
      intro b hb hnb; rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hexFree
      · exact fun hmem ↦ hfree₀ b hb hnb (hexSub hmem)

/-- Uniform interpolation implies Craig interpolation for any logic `L`. -/
theorem HasUIP.hasCIP {L : Set (Form α k)} (hL : IsLogic L) (h : HasUIP L) : HasCIP L := by
  intro φ ψ hφψ
  obtain ⟨θ, hsub, hfree, hφθ, hθψ⟩ :=
    exists_varElim_of_hasUIP hL h (φ.posVarList ++ φ.negVarList) φ ψ hφψ
  refine ⟨θ, ?_, hφθ, hθψ⟩
  intro a ha
  have haφ : a ∈ φ.vars := hsub ha
  have hamem : a ∈ φ.posVarList ++ φ.negVarList := by
    rw [List.mem_append, Form.mem_posVarList_iff, Form.mem_negVarList_iff]; exact haφ
  have haψ : a ∈ ψ.vars := by by_contra hna; exact hfree a hamem hna ha
  exact ⟨haφ, haψ⟩

end Interpolation

end Papers.arxiv_2208_05202
