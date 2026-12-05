module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, and Raheleh Jalali, "Uniform Lyndon interpolation for intuitionistic monotone modal
   logic", arXiv:2208.04607, https://arxiv.org/abs/2208.04607. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Syntax, Signed Variables, Weights, and Sequents for Intuitionistic Monotone Modal Logic

Foundational syntactic polarities, modal formulas $\mathcal{L} = \{\wedge, \vee, \to, \Box, \bot\}$
over `P : Type u`, bridges to `IntFormula`, Dyckhoff–Bílková formula weights and Dershowitz–Manna
multiset orderings, signed variable sets $V^+$, $V^-$, $V$ and $p^\circ$-freeness, and
single-conclusion multiset sequents.

## Main declarations

- `Papers.arxiv_2208_04607.Polarity`, `Polarity.dual`: syntactic variable polarities and duality.
- `Papers.arxiv_2208_04607.IntModalFormula`, `top`, `neg`, `biimp`, `conjList`, `disjList`,
  `map`, `bind`, `ofIntFormula`, `evalIntFormula`: modal language $\mathcal{L}$ and bridges.
- `IntModalFormula.weight`, `IntModalFormula.isDershowitzMannaLT_of_replace`: weight and ordering.
- `IntModalFormula.signedVars`, `posVars`, `negVars`, `vars`, `Occurs`, `IsSignedFree`,
  `IsVarFree`, `multisetSignedVars`, `multisetVars`: signed variable sets and freeness.
- `Papers.arxiv_2208_04607.ModalSequent`, `IsSingleConclusion`, `signedVars`, `vars`,
  `formMultiset`, `WeightLT`, `wellFounded_weightLT`: multiset sequents and weight order.

## Source correspondence

- `aiml22.tex` (`\label{sectionpreliminaries}`, lines 138–187):
  language $\mathcal{L}$ (`IntModalFormula`), `weight`, Dershowitz–Manna ordering, `Polarity`,
  signed variable sets (`posVars`, `negVars`, `signedVars`, `vars`), and $p^\circ$-free formulas.
- `aiml22.tex` (`\label{sectionsequent}`, lines 236–245):
  `ModalSequent`, `IsSingleConclusion`, `CommMonoid`, `signedVars`, `vars`, and `WeightLT`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_04607

public section

universe u v w

/-! ### Syntactic Variable Polarities -/

/-- Syntactic polarity (`pos` for $+$, `neg` for $-$) of propositional variable occurrences. -/
inductive Polarity : Type where
  /-- Positive variable occurrence polarity (`+`). -/
  | pos : Polarity
  /-- Negative variable occurrence polarity (`-`). -/
  | neg : Polarity
  deriving DecidableEq

namespace Polarity

instance instInhabited : Inhabited Polarity := ⟨.pos⟩

instance instFintype : Fintype Polarity where
  elems := {.pos, .neg}
  complete := by rintro (_ | _) <;> simp

/-- Involutive polarity duality swapping `pos` and `neg`. -/
def dual : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

lemma dual_def (c : Polarity) : c.dual = match c with | .pos => .neg | .neg => .pos := by rfl
@[simp, grind =] lemma dual_pos : pos.dual = neg := by rfl
@[simp, grind =] lemma dual_neg : neg.dual = pos := by rfl
@[simp, grind =] lemma dual_dual (c : Polarity) : c.dual.dual = c := by cases c <;> rfl
@[simp] lemma dual_ne_self (c : Polarity) : c.dual ≠ c := by cases c <;> decide
@[simp] lemma self_ne_dual (c : Polarity) : c ≠ c.dual := by cases c <;> decide

theorem dual_injective : Function.Injective dual := fun c₁ c₂ h ↦ by
  cases c₁ <;> cases c₂ <;> cases h <;> rfl

@[simp, grind =] lemma dual_inj {c₁ c₂ : Polarity} : c₁.dual = c₂.dual ↔ c₁ = c₂ :=
  dual_injective.eq_iff

end Polarity

/-! ### Intuitionistic Modal Formulas, Connectives, Substitution, and Weight -/

/-- Formulas of $\mathcal{L} = \{\wedge, \vee, \to, \Box, \bot\}$ over `P : Type u`. -/
inductive IntModalFormula (P : Type u) : Type u where
  /-- Atomic propositional variable. -/
  | var (p : P) : IntModalFormula P
  /-- Falsum constant $\bot$. -/
  | bot : IntModalFormula P
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : IntModalFormula P) : IntModalFormula P
  /-- Disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : IntModalFormula P) : IntModalFormula P
  /-- Implication $\varphi \to \psi$. -/
  | imp (φ ψ : IntModalFormula P) : IntModalFormula P
  /-- Monotone modality $\Box \varphi$. -/
  | box (φ : IntModalFormula P) : IntModalFormula P
  deriving DecidableEq

namespace IntModalFormula

section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}

instance instInhabited : Inhabited (IntModalFormula P) := ⟨bot⟩

/-- Syntactic verum abbreviation $\top \coloneqq \bot \to \bot$. -/
def top : IntModalFormula P := imp bot bot
@[grind =] lemma top_def : (top : IntModalFormula P) = imp bot bot := by rfl
theorem bot_ne_top : (bot : IntModalFormula P) ≠ top := by
  rw [top_def]; exact nofun
instance instNontrivial : Nontrivial (IntModalFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Syntactic negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
def neg (φ : IntModalFormula P) : IntModalFormula P := imp φ bot
@[grind =] lemma neg_def (φ : IntModalFormula P) : φ.neg = imp φ bot := by rfl

/-- Syntactic bi-implication $\varphi \leftrightarrow \psi$. -/
def biimp (φ ψ : IntModalFormula P) : IntModalFormula P := and (imp φ ψ) (imp ψ φ)
@[grind =] lemma biimp_def (φ ψ : IntModalFormula P) :
    φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := by rfl

/-- Right-associated finite conjunction $\bigwedge l$ with empty conjunction `top`. -/
def conjList (l : List (IntModalFormula P)) : IntModalFormula P := l.foldr .and .top
lemma conjList_def (l : List (IntModalFormula P)) : conjList l = l.foldr .and .top := by rfl
@[simp, grind =] lemma conjList_nil : conjList ([] : List (IntModalFormula P)) = .top := by rfl
@[simp, grind =] lemma conjList_cons (φ : IntModalFormula P) (l : List (IntModalFormula P)) :
    conjList (φ :: l) = φ.and (conjList l) := by rfl

/-- Right-associated finite disjunction $\bigvee l$ with empty disjunction `bot`. -/
def disjList (l : List (IntModalFormula P)) : IntModalFormula P := l.foldr .or .bot
lemma disjList_def (l : List (IntModalFormula P)) : disjList l = l.foldr .or .bot := by rfl
@[simp, grind =] lemma disjList_nil : disjList ([] : List (IntModalFormula P)) = .bot := by rfl
@[simp, grind =] lemma disjList_cons (φ : IntModalFormula P) (l : List (IntModalFormula P)) :
    disjList (φ :: l) = φ.or (disjList l) := by rfl

/-- Functorial variable renaming along `f : P → Q`. -/
def map (f : P → Q) : IntModalFormula P → IntModalFormula Q
  | var p => var (f p)
  | bot => bot
  | and φ ψ => and (map f φ) (map f ψ)
  | or φ ψ => or (map f φ) (map f ψ)
  | imp φ ψ => imp (map f φ) (map f ψ)
  | box φ => box (map f φ)

@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := by rfl
@[simp, grind =] lemma map_bot (f : P → Q) : (bot : IntModalFormula P).map f = bot := by rfl
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := by rfl
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := by rfl
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := by rfl
@[simp, grind =] lemma map_box (f : P → Q) (φ : IntModalFormula P) :
    (box φ).map f = box (φ.map f) := by rfl
@[simp, grind =] lemma map_top (f : P → Q) : (top : IntModalFormula P).map f = top := by
  rw [top_def]; rfl
@[simp, grind =] lemma map_neg (f : P → Q) (φ : IntModalFormula P) :
    φ.neg.map f = (φ.map f).neg := by rw [neg_def, neg_def]; rfl
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : IntModalFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := by rw [biimp_def, biimp_def]; rfl
@[simp, grind =] theorem map_id (φ : IntModalFormula P) : φ.map id = φ := by
  induction φ <;> simp [*]
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : IntModalFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]

/-- Simultaneous uniform substitution replacing each variable `p : P` with `σ p`. -/
def bind : IntModalFormula P → (P → IntModalFormula Q) → IntModalFormula Q
  | var p, σ => σ p
  | bot, _ => bot
  | and φ ψ, σ => and (φ.bind σ) (ψ.bind σ)
  | or φ ψ, σ => or (φ.bind σ) (ψ.bind σ)
  | imp φ ψ, σ => imp (φ.bind σ) (ψ.bind σ)
  | box φ, σ => box (φ.bind σ)

@[simp, grind =] lemma bind_var (p : P) (σ : P → IntModalFormula Q) :
    (var p).bind σ = σ p := by rfl
@[simp, grind =] lemma bind_bot (σ : P → IntModalFormula Q) :
    (bot : IntModalFormula P).bind σ = bot := by rfl
@[simp, grind =] lemma bind_and (φ ψ : IntModalFormula P) (σ : P → IntModalFormula Q) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := by rfl
@[simp, grind =] lemma bind_or (φ ψ : IntModalFormula P) (σ : P → IntModalFormula Q) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := by rfl
@[simp, grind =] lemma bind_imp (φ ψ : IntModalFormula P) (σ : P → IntModalFormula Q) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := by rfl
@[simp, grind =] lemma bind_box (φ : IntModalFormula P) (σ : P → IntModalFormula Q) :
    (box φ).bind σ = box (φ.bind σ) := by rfl
@[simp, grind =] lemma bind_top (σ : P → IntModalFormula Q) :
    (top : IntModalFormula P).bind σ = top := by rw [top_def]; rfl
@[simp, grind =] lemma bind_neg (φ : IntModalFormula P) (σ : P → IntModalFormula Q) :
    φ.neg.bind σ = (φ.bind σ).neg := by rw [neg_def, neg_def]; rfl
@[simp, grind =] lemma bind_biimp (φ ψ : IntModalFormula P) (σ : P → IntModalFormula Q) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := by rw [biimp_def, biimp_def]; rfl
@[simp, grind =] theorem bind_pure (φ : IntModalFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]
@[simp, grind =] theorem bind_bind (φ : IntModalFormula P) (σ : P → IntModalFormula Q)
    (τ : Q → IntModalFormula R) :
    (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by induction φ <;> simp [*]
@[grind =] theorem map_eq_bind (f : P → Q) (φ : IntModalFormula P) :
    φ.map f = φ.bind (var ∘ f) := by induction φ <;> simp [*]

/-- Canonical syntactic embedding of modal-free intuitionistic formulas into `IntModalFormula`. -/
def ofIntFormula : IntFormula P → IntModalFormula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => (ofIntFormula φ).and (ofIntFormula ψ)
  | .or φ ψ => (ofIntFormula φ).or (ofIntFormula ψ)
  | .imp φ ψ => (ofIntFormula φ).imp (ofIntFormula ψ)

@[simp, grind =] lemma ofIntFormula_var (p : P) : ofIntFormula (.var p) = .var p := by rfl
@[simp, grind =] lemma ofIntFormula_bot :
    ofIntFormula (.bot : IntFormula P) = .bot := by rfl
@[simp, grind =] lemma ofIntFormula_and (φ ψ : IntFormula P) :
    ofIntFormula (.and φ ψ) = (ofIntFormula φ).and (ofIntFormula ψ) := by rfl
@[simp, grind =] lemma ofIntFormula_or (φ ψ : IntFormula P) :
    ofIntFormula (.or φ ψ) = (ofIntFormula φ).or (ofIntFormula ψ) := by rfl
@[simp, grind =] lemma ofIntFormula_imp (φ ψ : IntFormula P) :
    ofIntFormula (.imp φ ψ) = (ofIntFormula φ).imp (ofIntFormula ψ) := by rfl
@[simp, grind =] lemma ofIntFormula_top :
    ofIntFormula (.top : IntFormula P) = .top := by rw [IntFormula.top_def, top_def]; simp
@[simp, grind =] lemma ofIntFormula_neg (φ : IntFormula P) :
    ofIntFormula φ.neg = (ofIntFormula φ).neg := by rw [IntFormula.neg_def, neg_def]; simp
@[simp, grind =] lemma ofIntFormula_biimp (φ ψ : IntFormula P) :
    ofIntFormula (φ.biimp ψ) = (ofIntFormula φ).biimp (ofIntFormula ψ) := by
  rw [IntFormula.biimp_def, biimp_def]; simp

theorem ofIntFormula_injective : Function.Injective (@ofIntFormula P) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> simp_all
  | bot => cases ψ <;> simp_all
  | and a b iha ihb =>
    cases ψ with
    | and a' b' =>
      simp only [ofIntFormula_and, IntModalFormula.and.injEq] at h
      exact congrArg₂ IntFormula.and (iha h.1) (ihb h.2)
    | _ => simp at h
  | or a b iha ihb =>
    cases ψ with
    | or a' b' =>
      simp only [ofIntFormula_or, IntModalFormula.or.injEq] at h
      exact congrArg₂ IntFormula.or (iha h.1) (ihb h.2)
    | _ => simp at h
  | imp a b iha ihb =>
    cases ψ with
    | imp a' b' =>
      simp only [ofIntFormula_imp, IntModalFormula.imp.injEq] at h
      exact congrArg₂ IntFormula.imp (iha h.1) (ihb h.2)
    | _ => simp at h

@[simp, grind =] lemma ofIntFormula_inj {φ ψ : IntFormula P} :
    ofIntFormula φ = ofIntFormula ψ ↔ φ = ψ := ofIntFormula_injective.eq_iff

/-- Structural realization of `IntFormula (IntModalFormula P)` inside `IntModalFormula P`. -/
def evalIntFormula : IntFormula (IntModalFormula P) → IntModalFormula P
  | .var χ => χ
  | .bot => .bot
  | .and φ ψ => (evalIntFormula φ).and (evalIntFormula ψ)
  | .or φ ψ => (evalIntFormula φ).or (evalIntFormula ψ)
  | .imp φ ψ => (evalIntFormula φ).imp (evalIntFormula ψ)

@[simp, grind =] lemma evalIntFormula_var (χ : IntModalFormula P) :
    evalIntFormula (.var χ) = χ := by rfl
@[simp, grind =] lemma evalIntFormula_bot :
    evalIntFormula (.bot : IntFormula (IntModalFormula P)) = .bot := by rfl
@[simp, grind =] lemma evalIntFormula_and (φ ψ : IntFormula (IntModalFormula P)) :
    evalIntFormula (.and φ ψ) = (evalIntFormula φ).and (evalIntFormula ψ) := by rfl
@[simp, grind =] lemma evalIntFormula_or (φ ψ : IntFormula (IntModalFormula P)) :
    evalIntFormula (.or φ ψ) = (evalIntFormula φ).or (evalIntFormula ψ) := by rfl
@[simp, grind =] lemma evalIntFormula_imp (φ ψ : IntFormula (IntModalFormula P)) :
    evalIntFormula (.imp φ ψ) = (evalIntFormula φ).imp (evalIntFormula ψ) := by rfl
@[simp, grind =] lemma evalIntFormula_top :
    evalIntFormula (.top : IntFormula (IntModalFormula P)) = .top := by
  rw [IntFormula.top_def, top_def]; simp
@[simp, grind =] lemma evalIntFormula_neg (φ : IntFormula (IntModalFormula P)) :
    evalIntFormula φ.neg = (evalIntFormula φ).neg := by rw [IntFormula.neg_def, neg_def]; simp
@[simp, grind =] lemma evalIntFormula_biimp (φ ψ : IntFormula (IntModalFormula P)) :
    evalIntFormula (φ.biimp ψ) = (evalIntFormula φ).biimp (evalIntFormula ψ) := by
  rw [IntFormula.biimp_def, biimp_def]; simp

@[simp, grind =] theorem evalIntFormula_map (σ : Q → IntModalFormula P) (φ₀ : IntFormula Q) :
    evalIntFormula (φ₀.map σ) = (ofIntFormula φ₀).bind σ := by
  induction φ₀ <;> simp [*]

theorem bind_evalIntFormula (φ₀ : IntFormula (IntModalFormula P)) (τ : P → IntModalFormula Q) :
    (evalIntFormula φ₀).bind τ = evalIntFormula (φ₀.map (fun χ ↦ χ.bind τ)) := by
  induction φ₀ <;> simp [*]

end Syntax

/-! ### Dyckhoff–Bílková Weight and Dershowitz–Manna Multiset Ordering -/

section Weight
variable {P : Type u}

/-- Dyckhoff–Bílková formula weight (`1` on atoms/$\bot$, `+1` on $\vee, \to, \Box$, `+2` on
$\wedge$). -/
def weight : IntModalFormula P → ℕ
  | var _ | bot => 1
  | or φ ψ | imp φ ψ => φ.weight + ψ.weight + 1
  | and φ ψ => φ.weight + ψ.weight + 2
  | box φ => φ.weight + 1

@[simp, grind =] lemma weight_var (p : P) : (var p).weight = 1 := by rfl
@[simp, grind =] lemma weight_bot : (bot : IntModalFormula P).weight = 1 := by rfl
@[simp, grind =] lemma weight_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).weight = φ.weight + ψ.weight + 1 := by rfl
@[simp, grind =] lemma weight_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).weight = φ.weight + ψ.weight + 1 := by rfl
@[simp, grind =] lemma weight_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).weight = φ.weight + ψ.weight + 2 := by rfl
@[simp, grind =] lemma weight_box (φ : IntModalFormula P) : (box φ).weight = φ.weight + 1 := by rfl
@[simp, grind =] lemma weight_top : (top : IntModalFormula P).weight = 3 := by rw [top_def]; simp
@[simp, grind =] lemma weight_neg (φ : IntModalFormula P) : φ.neg.weight = φ.weight + 2 := by
  rw [neg_def]; simp

theorem weight_pos (φ : IntModalFormula P) : 1 ≤ φ.weight := by cases φ <;> simp

theorem weight_eq_one_iff {φ : IntModalFormula P} :
    φ.weight = 1 ↔ (∃ p, φ = .var p) ∨ φ = .bot := by
  cases φ with
  | var p => simp
  | bot => simp
  | and ψ χ => simp
  | or ψ χ | imp ψ χ =>
    have := weight_pos ψ; have := weight_pos χ
    simp only [weight_or, weight_imp, reduceCtorEq, exists_false, or_self, iff_false]; omega
  | box ψ =>
    have := weight_pos ψ
    simp only [weight_box, reduceCtorEq, exists_false, or_self, iff_false]; omega

instance instPreorder : Preorder (IntModalFormula P) := Preorder.lift weight
instance instWellFoundedLT : WellFoundedLT (IntModalFormula P) :=
  InvImage.wf weight wellFounded_lt

lemma le_def {φ ψ : IntModalFormula P} : φ ≤ ψ ↔ φ.weight ≤ ψ.weight := by rfl
lemma lt_def {φ ψ : IntModalFormula P} : φ < ψ ↔ φ.weight < ψ.weight := by rfl

/-- Replacing a nonempty multiset `Z` in `X + Z` with `Y` of strictly lower formula weights yields
a strict `Multiset.IsDershowitzMannaLT` step. -/
theorem isDershowitzMannaLT_of_replace {X Y Z : Multiset (IntModalFormula P)} (hZ : Z ≠ 0)
    (hYZ : ∀ y ∈ Y, ∃ z ∈ Z, y.weight < z.weight) :
    Multiset.IsDershowitzMannaLT (X + Y) (X + Z) :=
  ⟨X, Y, Z, by simpa [lt_def] using hZ, rfl, rfl, fun y hy ↦ by
    obtain ⟨z, hz, hlt⟩ := hYZ y hy; exact ⟨z, hz, hlt⟩⟩

theorem isDershowitzMannaLT_self_cons (φ : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    Multiset.IsDershowitzMannaLT Γ (φ ::ₘ Γ) := by
  have hrep := isDershowitzMannaLT_of_replace (X := Γ) (Y := 0) (Z := {φ}) (by simp) (by simp)
  rwa [add_zero, add_comm, Multiset.singleton_add] at hrep

theorem isDershowitzMannaLT_cons_of_lt {ψ φ : IntModalFormula P}
    (Γ : Multiset (IntModalFormula P)) (h : ψ.weight < φ.weight) :
    Multiset.IsDershowitzMannaLT (ψ ::ₘ Γ) (φ ::ₘ Γ) := by
  have hrep := isDershowitzMannaLT_of_replace (X := Γ) (Y := {ψ}) (Z := {φ}) (by simp) (by simpa)
  rwa [add_comm Γ {ψ}, Multiset.singleton_add, add_comm Γ {φ}, Multiset.singleton_add] at hrep

theorem isDershowitzMannaLT_cons₂_of_lt {ψ₁ ψ₂ φ : IntModalFormula P}
    (Γ : Multiset (IntModalFormula P)) (h₁ : ψ₁.weight < φ.weight) (h₂ : ψ₂.weight < φ.weight) :
    Multiset.IsDershowitzMannaLT (ψ₁ ::ₘ ψ₂ ::ₘ Γ) (φ ::ₘ Γ) := by
  have hrep := isDershowitzMannaLT_of_replace (X := Γ) (Y := ψ₁ ::ₘ {ψ₂}) (Z := {φ})
    (by simp) (by simp [h₁, h₂])
  rwa [add_comm Γ (ψ₁ ::ₘ {ψ₂}), Multiset.cons_add, Multiset.singleton_add, add_comm Γ {φ},
    Multiset.singleton_add] at hrep

theorem isDershowitzMannaLT_of_le_of_ne {M N : Multiset (IntModalFormula P)}
    (hMN : M ≤ N) (hne : M ≠ N) : Multiset.IsDershowitzMannaLT M N := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.mp hMN
  have hZ : Z ≠ 0 := by rintro rfl; simp at hne
  simpa using isDershowitzMannaLT_of_replace (X := M) (Y := 0) (Z := Z) hZ (by simp)

theorem isDershowitzMannaLT_of_le_of_lt {M N K : Multiset (IntModalFormula P)}
    (hMN : M ≤ N) (hNK : Multiset.IsDershowitzMannaLT N K) :
    Multiset.IsDershowitzMannaLT M K := by
  rcases eq_or_ne M N with rfl | hne
  · exact hNK
  · exact (isDershowitzMannaLT_of_le_of_ne hMN hne).trans hNK

theorem isDershowitzMannaLT_add_left (Γ : Multiset (IntModalFormula P))
    {M N : Multiset (IntModalFormula P)} (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (Γ + M) (Γ + N) := by
  rcases h with ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
  exact ⟨Γ + X, Y, Z, hZ, (add_assoc Γ X Y).symm, (add_assoc Γ X Z).symm, hYZ⟩

end Weight

/-! ### Signed Variable Sets, Occurrence, and $p^\circ$-Freeness -/

section SignedVars
variable {P : Type u}

/-- Signed propositional variable set $V^\circ(\varphi)$ at polarity `c : Polarity`. -/
def signedVars : Polarity → IntModalFormula P → Set P
  | .pos, var p => {p}
  | .neg, var _ => ∅
  | _, bot => ∅
  | c, and φ ψ | c, or φ ψ => φ.signedVars c ∪ ψ.signedVars c
  | c, imp φ ψ => φ.signedVars c.dual ∪ ψ.signedVars c
  | c, box φ => φ.signedVars c

/-- Set $V^+(\varphi)$ of positive propositional variables occurring in `φ`. -/
def posVars (φ : IntModalFormula P) : Set P := φ.signedVars .pos
@[grind =] lemma posVars_def (φ : IntModalFormula P) :
    φ.posVars = φ.signedVars .pos := by rfl
/-- Set $V^-(\varphi)$ of negative propositional variables occurring in `φ`. -/
def negVars (φ : IntModalFormula P) : Set P := φ.signedVars .neg
@[grind =] lemma negVars_def (φ : IntModalFormula P) :
    φ.negVars = φ.signedVars .neg := by rfl
/-- Set $V(\varphi) = V^+(\varphi) \cup V^-(\varphi)$ of variables occurring in `φ`. -/
def vars (φ : IntModalFormula P) : Set P := φ.posVars ∪ φ.negVars
@[grind =] lemma vars_def (φ : IntModalFormula P) :
    φ.vars = φ.posVars ∪ φ.negVars := by rfl

@[simp, grind =] lemma signedVars_var_pos (p : P) : (var p).signedVars .pos = {p} := by rfl
@[simp, grind =] lemma signedVars_var_neg (p : P) : (var p).signedVars .neg = ∅ := by rfl
@[simp, grind =] lemma signedVars_bot (c : Polarity) :
    (bot : IntModalFormula P).signedVars c = ∅ := by cases c <;> rfl
@[simp, grind =] lemma signedVars_and (c : Polarity) (φ ψ : IntModalFormula P) :
    (φ.and ψ).signedVars c = φ.signedVars c ∪ ψ.signedVars c := by cases c <;> rfl
@[simp, grind =] lemma signedVars_or (c : Polarity) (φ ψ : IntModalFormula P) :
    (φ.or ψ).signedVars c = φ.signedVars c ∪ ψ.signedVars c := by cases c <;> rfl
@[simp, grind =] lemma signedVars_imp (c : Polarity) (φ ψ : IntModalFormula P) :
    (φ.imp ψ).signedVars c = φ.signedVars c.dual ∪ ψ.signedVars c := by cases c <;> rfl
@[simp, grind =] lemma signedVars_box (c : Polarity) (φ : IntModalFormula P) :
    (box φ).signedVars c = φ.signedVars c := by cases c <;> rfl
@[simp, grind =] lemma signedVars_top (c : Polarity) :
    (top : IntModalFormula P).signedVars c = ∅ := by rw [top_def]; simp
@[simp, grind =] lemma signedVars_neg (c : Polarity) (φ : IntModalFormula P) :
    φ.neg.signedVars c = φ.signedVars c.dual := by rw [neg_def]; simp
@[simp, grind =] lemma posVars_var (p : P) : (var p).posVars = {p} := by
  rw [posVars_def]; simp
@[simp, grind =] lemma posVars_bot : (bot : IntModalFormula P).posVars = ∅ := by
  rw [posVars_def]; simp
@[simp, grind =] lemma posVars_top : (top : IntModalFormula P).posVars = ∅ := by
  simp [posVars_def]
@[simp, grind =] lemma posVars_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).posVars = φ.posVars ∪ ψ.posVars := by simp [posVars_def]
@[simp, grind =] lemma posVars_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).posVars = φ.posVars ∪ ψ.posVars := by simp [posVars_def]
@[simp, grind =] lemma posVars_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).posVars = φ.negVars ∪ ψ.posVars := by simp [posVars_def, negVars_def]
@[simp, grind =] lemma posVars_box (φ : IntModalFormula P) :
    (box φ).posVars = φ.posVars := by simp [posVars_def]
@[simp, grind =] lemma negVars_var (p : P) : (var p).negVars = ∅ := by
  rw [negVars_def]; simp
@[simp, grind =] lemma negVars_bot : (bot : IntModalFormula P).negVars = ∅ := by
  rw [negVars_def]; simp
@[simp, grind =] lemma negVars_top : (top : IntModalFormula P).negVars = ∅ := by
  simp [negVars_def]
@[simp, grind =] lemma negVars_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).negVars = φ.negVars ∪ ψ.negVars := by simp [negVars_def]
@[simp, grind =] lemma negVars_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).negVars = φ.negVars ∪ ψ.negVars := by simp [negVars_def]
@[simp, grind =] lemma negVars_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).negVars = φ.posVars ∪ ψ.negVars := by simp [negVars_def, posVars_def]
@[simp, grind =] lemma negVars_box (φ : IntModalFormula P) :
    (box φ).negVars = φ.negVars := by simp [negVars_def]
@[simp, grind =] lemma vars_var (p : P) : (var p).vars = {p} := by simp [vars_def]
@[simp, grind =] lemma vars_bot : (bot : IntModalFormula P).vars = ∅ := by simp [vars_def]
@[simp, grind =] lemma vars_top : (top : IntModalFormula P).vars = ∅ := by simp [vars_def]
@[simp, grind =] lemma vars_and (φ ψ : IntModalFormula P) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := by ext p; simp [vars_def]; tauto
@[simp, grind =] lemma vars_or (φ ψ : IntModalFormula P) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := by ext p; simp [vars_def]; tauto
@[simp, grind =] lemma vars_imp (φ ψ : IntModalFormula P) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := by ext p; simp [vars_def]; tauto
@[simp, grind =] lemma vars_box (φ : IntModalFormula P) : (box φ).vars = φ.vars := by
  simp [vars_def]

theorem signedVars_subset_vars (c : Polarity) (φ : IntModalFormula P) :
    φ.signedVars c ⊆ φ.vars := by cases c <;> simp [vars_def, posVars_def, negVars_def]

theorem vars_eq_signedVars_union_dual (c : Polarity) (φ : IntModalFormula P) :
    φ.vars = φ.signedVars c ∪ φ.signedVars c.dual := by
  cases c <;> simp [vars_def, posVars_def, negVars_def, Set.union_comm]

@[simp, grind =] theorem signedVars_conjList (c : Polarity) (l : List (IntModalFormula P)) :
    (conjList l).signedVars c = {p | ∃ φ ∈ l, p ∈ φ.signedVars c} := by
  induction l with | nil => simp | cons φ l ih => ext p; simp [ih]

@[simp, grind =] theorem signedVars_disjList (c : Polarity) (l : List (IntModalFormula P)) :
    (disjList l).signedVars c = {p | ∃ φ ∈ l, p ∈ φ.signedVars c} := by
  induction l with | nil => simp | cons φ l ih => ext p; simp [ih]

/-- Syntactic occurrence predicate: `Occurs p φ` holds when atom `p` appears anywhere in `φ`. -/
def Occurs (p : P) : IntModalFormula P → Prop
  | var q => p = q
  | bot => False
  | and φ ψ | or φ ψ | imp φ ψ => Occurs p φ ∨ Occurs p ψ
  | box φ => Occurs p φ

lemma occurs_def (p : P) (φ : IntModalFormula P) :
    Occurs p φ = match φ with
      | var q => p = q
      | bot => False
      | and ψ χ | or ψ χ | imp ψ χ => Occurs p ψ ∨ Occurs p χ
      | box ψ => Occurs p ψ := by cases φ <;> rfl
@[simp, grind =] lemma occurs_var (p q : P) : Occurs p (var q) ↔ p = q := by
  rw [occurs_def]
@[simp, grind =] lemma occurs_bot (p : P) : Occurs p (bot : IntModalFormula P) ↔ False := by
  rw [occurs_def]
@[simp, grind =] lemma occurs_top (p : P) : Occurs p (top : IntModalFormula P) ↔ False := by
  rw [top_def, occurs_def]; simp [occurs_def]
@[simp, grind =] lemma occurs_and (p : P) (φ ψ : IntModalFormula P) :
    Occurs p (φ.and ψ) ↔ Occurs p φ ∨ Occurs p ψ := by rw [occurs_def]
@[simp, grind =] lemma occurs_or (p : P) (φ ψ : IntModalFormula P) :
    Occurs p (φ.or ψ) ↔ Occurs p φ ∨ Occurs p ψ := by rw [occurs_def]
@[simp, grind =] lemma occurs_imp (p : P) (φ ψ : IntModalFormula P) :
    Occurs p (φ.imp ψ) ↔ Occurs p φ ∨ Occurs p ψ := by rw [occurs_def]
@[simp, grind =] lemma occurs_box (p : P) (φ : IntModalFormula P) :
    Occurs p (box φ) ↔ Occurs p φ := by rw [occurs_def]

/-- A formula `φ` is $p^\circ$-free if `p ∉ φ.signedVars c`. -/
def IsSignedFree (c : Polarity) (p : P) (φ : IntModalFormula P) : Prop := p ∉ φ.signedVars c
lemma isSignedFree_def (c : Polarity) (p : P) (φ : IntModalFormula P) :
    IsSignedFree c p φ = (p ∉ φ.signedVars c) := by rfl
@[simp, grind =] lemma isSignedFree_iff {c : Polarity} {p : P} {φ : IntModalFormula P} :
    IsSignedFree c p φ ↔ p ∉ φ.signedVars c := by rfl

/-- A formula `φ` is $p$-free if `p ∉ φ.vars`. -/
def IsVarFree (p : P) (φ : IntModalFormula P) : Prop := p ∉ φ.vars
lemma isVarFree_def (p : P) (φ : IntModalFormula P) : IsVarFree p φ = (p ∉ φ.vars) := by rfl
@[simp, grind =] lemma isVarFree_iff {p : P} {φ : IntModalFormula P} :
    IsVarFree p φ ↔ p ∉ φ.vars := by rfl
theorem isVarFree_iff_isSignedFree {p : P} {φ : IntModalFormula P} :
    IsVarFree p φ ↔ IsSignedFree .pos p φ ∧ IsSignedFree .neg p φ := by
  simp [vars_def, posVars_def, negVars_def]

theorem vars_eq_setOf_occurs (φ : IntModalFormula P) : φ.vars = {p | Occurs p φ} := by
  induction φ with
  | var q => ext p; simp [eq_comm]
  | bot => ext p; simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => ext p; simp [ih₁, ih₂]
  | box _ ih => ext p; simp [ih]

theorem isVarFree_iff_not_occurs {p : P} {φ : IntModalFormula P} :
    IsVarFree p φ ↔ ¬ Occurs p φ := by
  rw [isVarFree_iff, vars_eq_setOf_occurs, Set.mem_ofPred_eq]

theorem finite_signedVars (c : Polarity) (φ : IntModalFormula P) : (φ.signedVars c).Finite := by
  induction φ generalizing c with
  | var p => cases c <;> simp
  | bot => simp
  | and _ _ ih₁ ih₂ => rw [signedVars_and]; exact (ih₁ c).union (ih₂ c)
  | or _ _ ih₁ ih₂ => rw [signedVars_or]; exact (ih₁ c).union (ih₂ c)
  | imp _ _ ih₁ ih₂ => rw [signedVars_imp]; exact (ih₁ c.dual).union (ih₂ c)
  | box _ ih => rw [signedVars_box]; exact ih c

theorem finite_vars (φ : IntModalFormula P) : φ.vars.Finite :=
  (finite_signedVars .pos φ).union (finite_signedVars .neg φ)

/-- Signed variable set $V^\circ(\Gamma)$ of a formula multiset. -/
def multisetSignedVars (c : Polarity) (Γ : Multiset (IntModalFormula P)) : Set P :=
  {p | ∃ φ ∈ Γ, p ∈ φ.signedVars c}
lemma multisetSignedVars_def (c : Polarity) (Γ : Multiset (IntModalFormula P)) :
    multisetSignedVars c Γ = {p | ∃ φ ∈ Γ, p ∈ φ.signedVars c} := by rfl
@[simp, grind =] lemma mem_multisetSignedVars {c : Polarity} {Γ : Multiset (IntModalFormula P)}
    {p : P} : p ∈ multisetSignedVars c Γ ↔ ∃ φ ∈ Γ, p ∈ φ.signedVars c := by rfl
@[simp, grind =] lemma multisetSignedVars_zero (c : Polarity) :
    multisetSignedVars c (0 : Multiset (IntModalFormula P)) = ∅ := by ext p; simp
@[simp, grind =] lemma multisetSignedVars_cons (c : Polarity) (φ : IntModalFormula P)
    (Γ : Multiset (IntModalFormula P)) :
    multisetSignedVars c (φ ::ₘ Γ) = φ.signedVars c ∪ multisetSignedVars c Γ := by ext p; simp
@[simp, grind =] lemma multisetSignedVars_singleton (c : Polarity) (φ : IntModalFormula P) :
    multisetSignedVars c ({φ} : Multiset (IntModalFormula P)) = φ.signedVars c := by ext p; simp
@[simp, grind =] lemma multisetSignedVars_add (c : Polarity) (Γ Δ : Multiset (IntModalFormula P)) :
    multisetSignedVars c (Γ + Δ) = multisetSignedVars c Γ ∪ multisetSignedVars c Δ := by
  ext p; simp [or_and_right, exists_or]

theorem multisetSignedVars_mono {c : Polarity} {Γ Δ : Multiset (IntModalFormula P)} (h : Γ ≤ Δ) :
    multisetSignedVars c Γ ⊆ multisetSignedVars c Δ :=
  fun _ ⟨φ, hφ, hp⟩ ↦ ⟨φ, Multiset.mem_of_le h hφ, hp⟩

theorem multisetSignedVars_erase_subset [DecidableEq (IntModalFormula P)] (c : Polarity)
    (Γ : Multiset (IntModalFormula P)) (φ : IntModalFormula P) :
    multisetSignedVars c (Γ.erase φ) ⊆ multisetSignedVars c Γ :=
  multisetSignedVars_mono (Multiset.erase_le φ Γ)

theorem finite_multisetSignedVars (c : Polarity) (Γ : Multiset (IntModalFormula P)) :
    (multisetSignedVars c Γ).Finite := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons φ Γ ih => simpa using (finite_signedVars c φ).union ih

/-- Unsigned variable set $V(\Gamma)$ of a formula multiset. -/
def multisetVars (Γ : Multiset (IntModalFormula P)) : Set P := {p | ∃ φ ∈ Γ, p ∈ φ.vars}
lemma multisetVars_def (Γ : Multiset (IntModalFormula P)) :
    multisetVars Γ = {p | ∃ φ ∈ Γ, p ∈ φ.vars} := by rfl
@[simp, grind =] lemma mem_multisetVars {Γ : Multiset (IntModalFormula P)} {p : P} :
    p ∈ multisetVars Γ ↔ ∃ φ ∈ Γ, p ∈ φ.vars := by rfl
@[simp, grind =] lemma multisetVars_zero :
    multisetVars (0 : Multiset (IntModalFormula P)) = ∅ := by ext p; simp
@[simp, grind =] lemma multisetVars_cons (φ : IntModalFormula P)
    (Γ : Multiset (IntModalFormula P)) :
    multisetVars (φ ::ₘ Γ) = φ.vars ∪ multisetVars Γ := by ext p; simp
@[simp, grind =] lemma multisetVars_singleton (φ : IntModalFormula P) :
    multisetVars ({φ} : Multiset (IntModalFormula P)) = φ.vars := by ext p; simp
@[simp, grind =] lemma multisetVars_add (Γ Δ : Multiset (IntModalFormula P)) :
    multisetVars (Γ + Δ) = multisetVars Γ ∪ multisetVars Δ := by
  ext p; simp [or_and_right, exists_or]

theorem multisetVars_eq_union (Γ : Multiset (IntModalFormula P)) :
    multisetVars Γ = multisetSignedVars .pos Γ ∪ multisetSignedVars .neg Γ := by
  ext p; simp [vars_def, posVars_def, negVars_def, and_or_left, exists_or]

theorem multisetVars_mono {Γ Δ : Multiset (IntModalFormula P)} (h : Γ ≤ Δ) :
    multisetVars Γ ⊆ multisetVars Δ :=
  fun _ ⟨φ, hφ, hp⟩ ↦ ⟨φ, Multiset.mem_of_le h hφ, hp⟩

theorem multisetVars_erase_subset [DecidableEq (IntModalFormula P)]
    (Γ : Multiset (IntModalFormula P)) (φ : IntModalFormula P) :
    multisetVars (Γ.erase φ) ⊆ multisetVars Γ :=
  multisetVars_mono (Multiset.erase_le φ Γ)

theorem finite_multisetVars (Γ : Multiset (IntModalFormula P)) : (multisetVars Γ).Finite := by
  rw [multisetVars_eq_union]
  exact (finite_multisetSignedVars .pos Γ).union (finite_multisetSignedVars .neg Γ)

end SignedVars

end IntModalFormula

/-! ### Multiset Sequents, Single-Conclusion Invariant, and Weight Order -/

/-- Two-sided multiset sequent `Γ ⇒ Δ` (`ant := Γ`, `succ := Δ`). -/
@[ext] structure ModalSequent (P : Type u) : Type u where
  /-- Antecedent formula multiset $S^a$ of the sequent. -/
  ant : Multiset (IntModalFormula P)
  /-- Succedent formula multiset $S^s$ of the sequent. -/
  succ : Multiset (IntModalFormula P)

namespace ModalSequent

section Basics
variable {P : Type u}

/-- A sequent is single-conclusion if its succedent has at most one formula (`succ.card ≤ 1`). -/
def IsSingleConclusion (S : ModalSequent P) : Prop := S.succ.card ≤ 1
lemma isSingleConclusion_def (S : ModalSequent P) :
    IsSingleConclusion S = (S.succ.card ≤ 1) := by rfl
@[simp, grind =] lemma isSingleConclusion_iff {S : ModalSequent P} :
    IsSingleConclusion S ↔ S.succ.card ≤ 1 := by rfl
lemma isSingleConclusion_zero (Γ : Multiset (IntModalFormula P)) :
    IsSingleConclusion ⟨Γ, 0⟩ := by simp
lemma isSingleConclusion_singleton (Γ : Multiset (IntModalFormula P))
    (φ : IntModalFormula P) : IsSingleConclusion ⟨Γ, {φ}⟩ := by simp

instance instCommMonoid : CommMonoid (ModalSequent P) where
  one := ⟨0, 0⟩
  mul S T := ⟨S.ant + T.ant, S.succ + T.succ⟩
  mul_assoc S T U := by ext <;> exact add_assoc _ _ _
  one_mul S := by ext <;> exact zero_add _
  mul_one S := by ext <;> exact add_zero _
  mul_comm S T := by ext <;> exact add_comm _ _

@[simp, grind =] lemma one_ant : (1 : ModalSequent P).ant = 0 := by rfl
@[simp, grind =] lemma one_succ : (1 : ModalSequent P).succ = 0 := by rfl
@[simp, grind =] lemma mul_ant (S T : ModalSequent P) : (S * T).ant = S.ant + T.ant := by rfl
@[simp, grind =] lemma mul_succ (S T : ModalSequent P) : (S * T).succ = S.succ + T.succ := by rfl

/-- Signed variable set $V^\circ(S) = V^\diamond(S^a) \cup V^\circ(S^s)$ of a sequent `S`. -/
def signedVars (c : Polarity) (S : ModalSequent P) : Set P :=
  IntModalFormula.multisetSignedVars c.dual S.ant ∪ IntModalFormula.multisetSignedVars c S.succ
lemma signedVars_def (c : Polarity) (S : ModalSequent P) :
    S.signedVars c = IntModalFormula.multisetSignedVars c.dual S.ant ∪
      IntModalFormula.multisetSignedVars c S.succ := by rfl
@[simp, grind =] lemma mem_signedVars {c : Polarity} {S : ModalSequent P} {p : P} :
    p ∈ S.signedVars c ↔
      (∃ φ ∈ S.ant, p ∈ φ.signedVars c.dual) ∨ (∃ φ ∈ S.succ, p ∈ φ.signedVars c) := by rfl
@[simp, grind =] lemma signedVars_one (c : Polarity) :
    (1 : ModalSequent P).signedVars c = ∅ := by simp [signedVars_def]
@[simp, grind =] lemma signedVars_mul (c : Polarity) (S T : ModalSequent P) :
    (S * T).signedVars c = S.signedVars c ∪ T.signedVars c := by
  ext p
  simp only [signedVars_def, mul_ant, mul_succ, IntModalFormula.multisetSignedVars_add,
    Set.mem_union]
  tauto

theorem finite_signedVars (c : Polarity) (S : ModalSequent P) : (S.signedVars c).Finite :=
  (IntModalFormula.finite_multisetSignedVars c.dual S.ant).union
    (IntModalFormula.finite_multisetSignedVars c S.succ)

/-- Unsigned variable set $V(S) = V(S^a) \cup V(S^s)$ of a sequent `S`. -/
def vars (S : ModalSequent P) : Set P :=
  IntModalFormula.multisetVars S.ant ∪ IntModalFormula.multisetVars S.succ
lemma vars_def (S : ModalSequent P) :
    S.vars = IntModalFormula.multisetVars S.ant ∪ IntModalFormula.multisetVars S.succ := by rfl
@[simp, grind =] lemma mem_vars {S : ModalSequent P} {p : P} :
    p ∈ S.vars ↔ (∃ φ ∈ S.ant, p ∈ φ.vars) ∨ (∃ φ ∈ S.succ, p ∈ φ.vars) := by rfl

theorem vars_eq_signedVars_union_dual (c : Polarity) (S : ModalSequent P) :
    S.vars = S.signedVars c ∪ S.signedVars c.dual := by
  ext p
  cases c <;>
    simp only [vars_def, signedVars_def, IntModalFormula.multisetVars_def,
      IntModalFormula.multisetSignedVars_def, IntModalFormula.vars_def,
      IntModalFormula.posVars_def, IntModalFormula.negVars_def, Polarity.dual_pos,
      Polarity.dual_neg, Set.mem_union, Set.mem_ofPred_eq] <;>
    constructor
  · rintro (⟨φ, hφ, hp | hp⟩ | ⟨φ, hφ, hp | hp⟩)
    · exact Or.inr (Or.inl ⟨φ, hφ, hp⟩)
    · exact Or.inl (Or.inl ⟨φ, hφ, hp⟩)
    · exact Or.inl (Or.inr ⟨φ, hφ, hp⟩)
    · exact Or.inr (Or.inr ⟨φ, hφ, hp⟩)
  · rintro ((⟨φ, hφ, hp⟩ | ⟨φ, hφ, hp⟩) | (⟨φ, hφ, hp⟩ | ⟨φ, hφ, hp⟩))
    · exact Or.inl ⟨φ, hφ, Or.inr hp⟩
    · exact Or.inr ⟨φ, hφ, Or.inl hp⟩
    · exact Or.inl ⟨φ, hφ, Or.inl hp⟩
    · exact Or.inr ⟨φ, hφ, Or.inr hp⟩
  · rintro (⟨φ, hφ, hp | hp⟩ | ⟨φ, hφ, hp | hp⟩)
    · exact Or.inl (Or.inl ⟨φ, hφ, hp⟩)
    · exact Or.inr (Or.inl ⟨φ, hφ, hp⟩)
    · exact Or.inr (Or.inr ⟨φ, hφ, hp⟩)
    · exact Or.inl (Or.inr ⟨φ, hφ, hp⟩)
  · rintro ((⟨φ, hφ, hp⟩ | ⟨φ, hφ, hp⟩) | (⟨φ, hφ, hp⟩ | ⟨φ, hφ, hp⟩))
    · exact Or.inl ⟨φ, hφ, Or.inl hp⟩
    · exact Or.inr ⟨φ, hφ, Or.inr hp⟩
    · exact Or.inl ⟨φ, hφ, Or.inr hp⟩
    · exact Or.inr ⟨φ, hφ, Or.inl hp⟩

/-- Combined formula multiset `S.ant + S.succ`. -/
def formMultiset (S : ModalSequent P) : Multiset (IntModalFormula P) := S.ant + S.succ
lemma formMultiset_def (S : ModalSequent P) : S.formMultiset = S.ant + S.succ := by rfl
@[simp, grind =] lemma formMultiset_mk (Γ Δ : Multiset (IntModalFormula P)) :
    (⟨Γ, Δ⟩ : ModalSequent P).formMultiset = Γ + Δ := by rfl

/-- Strict Dershowitz–Manna sequent order `S ≺ T`. -/
def WeightLT (S T : ModalSequent P) : Prop :=
  Multiset.IsDershowitzMannaLT S.formMultiset T.formMultiset
lemma weightLT_def (S T : ModalSequent P) :
    WeightLT S T = Multiset.IsDershowitzMannaLT S.formMultiset T.formMultiset := by rfl
@[grind =] lemma weightLT_iff {S T : ModalSequent P} :
    WeightLT S T ↔ Multiset.IsDershowitzMannaLT S.formMultiset T.formMultiset := by rfl
theorem WeightLT.trans {S T U : ModalSequent P} (h₁ : WeightLT S T) (h₂ : WeightLT T U) :
    WeightLT S U := Multiset.IsDershowitzMannaLT.trans h₁ h₂
theorem wellFounded_weightLT : WellFounded (@WeightLT P) :=
  InvImage.wf formMultiset Multiset.wellFounded_isDershowitzMannaLT
instance instWellFoundedRelation : WellFoundedRelation (ModalSequent P) :=
  ⟨WeightLT, wellFounded_weightLT⟩

end Basics

end ModalSequent

end

end Papers.arxiv_2208_04607
