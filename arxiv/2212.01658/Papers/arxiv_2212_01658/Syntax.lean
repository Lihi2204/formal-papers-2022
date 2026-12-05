module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouko Väänänen, "The Strategic Balance of
   Games in Logic", arXiv:2212.01658 (2022-12-03; no local arxiv_metadata.json version suffix),
   https://arxiv.org/abs/2212.01658. Original paper copyright (c) 2022 Jouko Väänänen, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import PaperLib.ModelTheory.Semantics.SemiringSyntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import TauCeti.ModelTheory.Infinitary.LanguageMap
public import TauCeti.ModelTheory.Infinitary.QuantifierRank
public import TauCeti.ModelTheory.Infinitary.Semantics

import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Negation Normal Form Syntax and Semantics for First-Order and Infinitary Logic

This module builds paper-specific semantics, syntactic fragment predicates, and infinitary bridges
for first-order Negation Normal Form syntax (`FirstOrder.Language.NNFFormula`,
`FirstOrder.Language.NNFSentence` from `PaperLib.ModelTheory.Semantics.SemiringSyntax`) and
defines infinitary Negation Normal Form logic $L_{\infty\omega}$
(`Papers.arxiv_2212_01658.InfNNF`, `Papers.arxiv_2212_01658.InfNNFSentence`,
`Papers.arxiv_2212_01658.InfNNFSentenceOmega`) over arbitrary signatures `FirstOrder.Language`.

Both types translate faithfully to and from Mathlib's `FirstOrder.Language.BoundedFormula` and
`TauCeti`'s `FirstOrder.Language.BoundedFormulaInf`, preserving realization in all structures and
quantifier rank identically.

## Main declarations

- `Papers.arxiv_2212_01658.nnfRealize`, `Papers.arxiv_2212_01658.nnfSentenceRealize`:
  direct Tarskian realization for `FirstOrder.Language.NNFFormula` / `NNFSentence`, proved
  equivalent to `toBoundedFormula.Realize`.
- `Papers.arxiv_2212_01658.NNFIsLiteral`, `Papers.arxiv_2212_01658.NNFNoEqual`,
  `Papers.arxiv_2212_01658.NNFIsPositive`, `Papers.arxiv_2212_01658.NNFIsExistential`,
  `Papers.arxiv_2212_01658.NNFIsUniversal`, `Papers.arxiv_2212_01658.NNFIsPropositional`.
- `Papers.arxiv_2212_01658.quantifierRank_nnfToBoundedFormula`,
  `Papers.arxiv_2212_01658.boundedFormula_quantifierRank_toNNF`,
  `Papers.arxiv_2212_01658.boundedFormula_realize_toNNF`: rank- and semantics-preserving
  bridges between `FirstOrder.Language.NNFFormula` and `FirstOrder.Language.BoundedFormula`.
- `Papers.arxiv_2212_01658.InfNNF`, `Papers.arxiv_2212_01658.InfNNFSentence`,
  `Papers.arxiv_2212_01658.InfNNFSentenceOmega`: $L_{\infty\omega}$ (and $L_{\omega_1\omega}$
  for `κ = ℕ`) bounded formulas and sentences in negation normal form.
- `Papers.arxiv_2212_01658.InfNNF.Realize`, `Papers.arxiv_2212_01658.InfNNFSentence.Realize`,
  `Papers.arxiv_2212_01658.InfNNF.neg`, `Papers.arxiv_2212_01658.InfNNF.qrank`,
  `Papers.arxiv_2212_01658.InfNNF.IsPositive`, `Papers.arxiv_2212_01658.InfNNF.IsExistential`,
  `Papers.arxiv_2212_01658.InfNNF.IsUniversal`.
- `Papers.arxiv_2212_01658.InfNNF.toBoundedFormulaInf`,
  `Papers.arxiv_2212_01658.BoundedFormulaInf.toInfNNF`,
  `Papers.arxiv_2212_01658.nnfToInfNNF`: rank- and semantics-preserving bridges between `InfNNF`,
  `FirstOrder.Language.NNFFormula`, and `FirstOrder.Language.BoundedFormulaInf`.
- `Papers.arxiv_2212_01658.LHom.onNNFFormula`, `Papers.arxiv_2212_01658.LHom.onInfNNF`:
  language-map transport of NNF formulas.
-/

@[expose] public section

universe u v u' v' u'' uι uκ w

namespace Papers.arxiv_2212_01658

open FirstOrder Language Structure

/-! ### First-order Negation Normal Form semantics, fragments, and bridges -/

section FinitaryNNF

variable {L : Language.{u, v}} {α : Type u'} {β : Type u''} {n : ℕ}

/-- Direct Tarskian realization of a canonical `FirstOrder.Language.NNFFormula` in an
`L`-structure `M`. -/
def nnfRealize {M : Type w} [L.Structure M] :
    ∀ {n : ℕ}, NNFFormula L α n → (α → M) → (Fin n → M) → Prop
  | _, .top, _, _ => True
  | _, .bot, _, _ => False
  | _, .equal t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .notEqual t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) ≠ t₂.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .negRel R ts, v, xs => ¬Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .and φ ψ, v, xs => nnfRealize φ v xs ∧ nnfRealize ψ v xs
  | _, .or φ ψ, v, xs => nnfRealize φ v xs ∨ nnfRealize ψ v xs
  | _, .all φ, v, xs => ∀ a : M, nnfRealize φ v (Fin.snoc xs a)
  | _, .ex φ, v, xs => ∃ a : M, nnfRealize φ v (Fin.snoc xs a)

section NNFRealizeSimp

variable {M : Type w} [L.Structure M] {v : α → M} {xs : Fin n → M}

@[simp, grind =]
theorem nnfRealize_top : nnfRealize (.top : NNFFormula L α n) v xs ↔ True := Iff.rfl

@[simp, grind =]
theorem nnfRealize_bot : nnfRealize (.bot : NNFFormula L α n) v xs ↔ False := Iff.rfl

@[simp, grind =]
theorem nnfRealize_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    nnfRealize (NNFFormula.equal t₁ t₂) v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem nnfRealize_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    nnfRealize (NNFFormula.notEqual t₁ t₂) v xs ↔
      t₁.realize (Sum.elim v xs) ≠ t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem nnfRealize_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    nnfRealize (NNFFormula.rel R ts) v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem nnfRealize_negRel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    nnfRealize (NNFFormula.negRel R ts) v xs ↔
      ¬Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem nnfRealize_and (φ ψ : NNFFormula L α n) :
    nnfRealize (φ.and ψ) v xs ↔ nnfRealize φ v xs ∧ nnfRealize ψ v xs := Iff.rfl

@[simp, grind =]
theorem nnfRealize_or (φ ψ : NNFFormula L α n) :
    nnfRealize (φ.or ψ) v xs ↔ nnfRealize φ v xs ∨ nnfRealize ψ v xs := Iff.rfl

@[simp, grind =]
theorem nnfRealize_all (φ : NNFFormula L α (n + 1)) :
    nnfRealize φ.all v xs ↔ ∀ a : M, nnfRealize φ v (Fin.snoc xs a) := Iff.rfl

@[simp, grind =]
theorem nnfRealize_ex (φ : NNFFormula L α (n + 1)) :
    nnfRealize φ.ex v xs ↔ ∃ a : M, nnfRealize φ v (Fin.snoc xs a) := Iff.rfl

end NNFRealizeSimp

@[simp, grind =]
theorem nnfRealize_neg {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : NNFFormula L α n) (v : α → M) (xs : Fin n → M),
      nnfRealize φ.neg v xs ↔ ¬nnfRealize φ v xs
  | _, .top, _, _ => by simp [NNFFormula.neg]
  | _, .bot, _, _ => by simp [NNFFormula.neg]
  | _, .equal _ _, _, _ => by simp [NNFFormula.neg]
  | _, .notEqual _ _, _, _ => by simp [NNFFormula.neg]
  | _, .rel _ _, _, _ => by simp [NNFFormula.neg]
  | _, .negRel _ _, _, _ => by simp [NNFFormula.neg]
  | _, .and φ ψ, v, xs => by
    simp only [NNFFormula.neg_and, nnfRealize_or, nnfRealize_neg φ, nnfRealize_neg ψ,
      nnfRealize_and, not_and_or]
  | _, .or φ ψ, v, xs => by
    simp only [NNFFormula.neg_or, nnfRealize_and, nnfRealize_neg φ, nnfRealize_neg ψ,
      nnfRealize_or, not_or]
  | _, .all φ, v, xs => by
    simp only [NNFFormula.neg_all, nnfRealize_ex, nnfRealize_neg φ, nnfRealize_all, not_forall]
  | _, .ex φ, v, xs => by
    simp only [NNFFormula.neg_ex, nnfRealize_all, nnfRealize_neg φ, nnfRealize_ex, not_exists]

/-- Predicate characterizing canonical NNF formulas that are literals (constants, atomic formulas,
or negated atomic formulas). -/
inductive NNFIsLiteral : ∀ {n : ℕ}, NNFFormula L α n → Prop where
  | top {n : ℕ} : NNFIsLiteral (.top : NNFFormula L α n)
  | bot {n : ℕ} : NNFIsLiteral (.bot : NNFFormula L α n)
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : NNFIsLiteral (NNFFormula.equal t₁ t₂)
  | notEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : NNFIsLiteral (NNFFormula.notEqual t₁ t₂)
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NNFIsLiteral (NNFFormula.rel R ts)
  | negRel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      NNFIsLiteral (NNFFormula.negRel R ts)

/-- Predicate asserting that a canonical NNF formula contains no identity symbol (`equal` or
`notEqual`). -/
def NNFNoEqual : ∀ {n : ℕ}, NNFFormula L α n → Prop
  | _, .top => True
  | _, .bot => True
  | _, .equal _ _ => False
  | _, .notEqual _ _ => False
  | _, .rel _ _ => True
  | _, .negRel _ _ => True
  | _, .and φ ψ => NNFNoEqual φ ∧ NNFNoEqual ψ
  | _, .or φ ψ => NNFNoEqual φ ∧ NNFNoEqual ψ
  | _, .all φ => NNFNoEqual φ
  | _, .ex φ => NNFNoEqual φ

/-- Predicate asserting that a canonical NNF formula is positive (contains no negated atomic
formulas `notEqual` or `negRel`). -/
def NNFIsPositive : ∀ {n : ℕ}, NNFFormula L α n → Prop
  | _, .top => True
  | _, .bot => True
  | _, .equal _ _ => True
  | _, .notEqual _ _ => False
  | _, .rel _ _ => True
  | _, .negRel _ _ => False
  | _, .and φ ψ => NNFIsPositive φ ∧ NNFIsPositive ψ
  | _, .or φ ψ => NNFIsPositive φ ∧ NNFIsPositive ψ
  | _, .all φ => NNFIsPositive φ
  | _, .ex φ => NNFIsPositive φ

/-- Predicate asserting that a canonical NNF formula has no universal quantifiers (`∀`). -/
def NNFIsExistential : ∀ {n : ℕ}, NNFFormula L α n → Prop
  | _, .top => True
  | _, .bot => True
  | _, .equal _ _ => True
  | _, .notEqual _ _ => True
  | _, .rel _ _ => True
  | _, .negRel _ _ => True
  | _, .and φ ψ => NNFIsExistential φ ∧ NNFIsExistential ψ
  | _, .or φ ψ => NNFIsExistential φ ∧ NNFIsExistential ψ
  | _, .all _ => False
  | _, .ex φ => NNFIsExistential φ

/-- Predicate asserting that a canonical NNF formula has no existential quantifiers (`∃`). -/
def NNFIsUniversal : ∀ {n : ℕ}, NNFFormula L α n → Prop
  | _, .top => True
  | _, .bot => True
  | _, .equal _ _ => True
  | _, .notEqual _ _ => True
  | _, .rel _ _ => True
  | _, .negRel _ _ => True
  | _, .and φ ψ => NNFIsUniversal φ ∧ NNFIsUniversal ψ
  | _, .or φ ψ => NNFIsUniversal φ ∧ NNFIsUniversal ψ
  | _, .all φ => NNFIsUniversal φ
  | _, .ex _ => False

/-- Predicate asserting that a canonical NNF formula is quantifier-free (`NNFIsExistential` and
`NNFIsUniversal`). -/
def NNFIsPropositional (φ : NNFFormula L α n) : Prop := NNFIsExistential φ ∧ NNFIsUniversal φ

@[simp, grind =]
theorem nnfRealize_toBoundedFormula {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : NNFFormula L α n) (v : α → M) (xs : Fin n → M),
      φ.toBoundedFormula.Realize v xs ↔ nnfRealize φ v xs
  | _, .top, _, _ => by simp [NNFFormula.toBoundedFormula]
  | _, .bot, _, _ => by simp [NNFFormula.toBoundedFormula]
  | _, .equal _ _, _, _ => by simp [NNFFormula.toBoundedFormula]
  | _, .notEqual _ _, _, _ => by simp [NNFFormula.toBoundedFormula]
  | _, .rel _ _, _, _ => by simp [NNFFormula.toBoundedFormula]
  | _, .negRel _ _, _, _ => by simp [NNFFormula.toBoundedFormula]
  | _, .and φ ψ, v, xs => by
    simp only [NNFFormula.toBoundedFormula_and, BoundedFormula.realize_inf, nnfRealize_and,
      nnfRealize_toBoundedFormula φ v xs, nnfRealize_toBoundedFormula ψ v xs]
  | _, .or φ ψ, v, xs => by
    simp only [NNFFormula.toBoundedFormula_or, BoundedFormula.realize_sup, nnfRealize_or,
      nnfRealize_toBoundedFormula φ v xs, nnfRealize_toBoundedFormula ψ v xs]
  | _, .all φ, v, xs => by
    simp only [NNFFormula.toBoundedFormula_all, BoundedFormula.realize_all, nnfRealize_all,
      nnfRealize_toBoundedFormula φ v]
  | _, .ex φ, v, xs => by
    simp only [NNFFormula.toBoundedFormula_ex, BoundedFormula.realize_ex, nnfRealize_ex,
      nnfRealize_toBoundedFormula φ v]

@[simp, grind =]
theorem quantifierRank_nnfToBoundedFormula :
    ∀ {n : ℕ} (φ : NNFFormula L α n),
      φ.toBoundedFormula.quantifierRank = φ.quantifierRank
  | _, .top => by simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank]
  | _, .bot => rfl
  | _, .equal _ _ => rfl
  | _, .notEqual _ _ => by simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank]
  | _, .rel _ _ => rfl
  | _, .negRel _ _ => by simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank]
  | _, .and φ ψ => by
    simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank,
      quantifierRank_nnfToBoundedFormula φ, quantifierRank_nnfToBoundedFormula ψ]
  | _, .or φ ψ => by
    simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank,
      quantifierRank_nnfToBoundedFormula φ, quantifierRank_nnfToBoundedFormula ψ]
  | _, .all φ => by
    simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank,
      quantifierRank_nnfToBoundedFormula φ]
  | _, .ex φ => by
    simp [NNFFormula.toBoundedFormula, NNFFormula.quantifierRank,
      quantifierRank_nnfToBoundedFormula φ]

/-- Realization of a canonical first-order NNF sentence in an `L`-structure `M`. -/
def nnfSentenceRealize (φ : NNFSentence L) (M : Type w) [L.Structure M] : Prop :=
  nnfRealize (M := M) φ Empty.elim Fin.elim0

/-- Definitional unfolding of `nnfSentenceRealize`. -/
theorem nnfSentenceRealize_def (φ : NNFSentence L) (M : Type w) [L.Structure M] :
    nnfSentenceRealize φ M ↔ nnfRealize (M := M) φ Empty.elim Fin.elim0 := Iff.rfl

/-- `nnfSentenceRealize` agrees with Mathlib's `Sentence.Realize` under `toBoundedFormula`. -/
@[simp, grind =]
theorem nnfSentenceRealize_toBoundedFormula (φ : NNFSentence L) (M : Type w) [L.Structure M] :
    M ⊨ φ.toBoundedFormula ↔ nnfSentenceRealize φ M := by
  simpa only [Sentence.Realize, Formula.Realize, nnfSentenceRealize_def,
    Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
    nnfRealize_toBoundedFormula (M := M) φ Empty.elim Fin.elim0

@[simp, grind =]
theorem boundedFormula_realize_toNNF {M : Type w} [L.Structure M]
    {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    nnfRealize φ.toNNF v xs ↔ φ.Realize v xs :=
  (nnfRealize_toBoundedFormula φ.toNNF v xs).symm.trans (BoundedFormula.realize_toNNF φ v xs)

@[simp, grind =]
theorem boundedFormula_quantifierRank_toNNF :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), φ.toNNF.quantifierRank = φ.quantifierRank
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .imp φ ψ => by
    simp [BoundedFormula.toNNF, BoundedFormula.quantifierRank,
      boundedFormula_quantifierRank_toNNF φ, boundedFormula_quantifierRank_toNNF ψ]
  | _, .all φ => by
    simp [BoundedFormula.toNNF, BoundedFormula.quantifierRank,
      boundedFormula_quantifierRank_toNNF φ]

end FinitaryNNF

/-! ### Infinitary Negation Normal Form formulas ($L_{\infty\omega}$ and $L_{\omega_1\omega}$) -/

/-- An infinitary $L_{\infty\omega}$ bounded formula in Negation Normal Form with branching
carrier `κ`, free variables `α`, and `n` bound-variable slots. -/
inductive InfNNF (L : Language.{u, v}) (κ : Type uκ) (α : Type u') :
    ℕ → Type (max u v u' uκ) where
  /-- The false formula `⊥`. -/
  | falsum {n : ℕ} : InfNNF L κ α n
  /-- The true formula `⊤`. -/
  | verum {n : ℕ} : InfNNF L κ α n
  /-- Atomic equality `t₁ = t₂`. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : InfNNF L κ α n
  /-- Negated atomic equality `¬(t₁ = t₂)`. -/
  | notEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : InfNNF L κ α n
  /-- Atomic relation `R(ts)`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : InfNNF L κ α n
  /-- Negated atomic relation `¬R(ts)`. -/
  | notRel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : InfNNF L κ α n
  /-- Binary conjunction `φ ∧ ψ`. -/
  | inf {n : ℕ} (φ ψ : InfNNF L κ α n) : InfNNF L κ α n
  /-- Binary disjunction `φ ∨ ψ`. -/
  | sup {n : ℕ} (φ ψ : InfNNF L κ α n) : InfNNF L κ α n
  /-- Infinitary conjunction `⋀_{i : κ} φs i`. -/
  | iInf {n : ℕ} (φs : κ → InfNNF L κ α n) : InfNNF L κ α n
  /-- Infinitary disjunction `⋁_{i : κ} φs i`. -/
  | iSup {n : ℕ} (φs : κ → InfNNF L κ α n) : InfNNF L κ α n
  /-- Universal quantification `∀ x, φ`. -/
  | all {n : ℕ} (φ : InfNNF L κ α (n + 1)) : InfNNF L κ α n
  /-- Existential quantification `∃ x, φ`. -/
  | ex {n : ℕ} (φ : InfNNF L κ α (n + 1)) : InfNNF L κ α n

/-- An infinitary $L_{\infty\omega}$ sentence in NNF with branching carrier `κ`. -/
abbrev InfNNFSentence (L : Language.{u, v}) (κ : Type uκ) := InfNNF L κ Empty 0

/-- An $L_{\omega_1\omega}$ sentence in NNF (countable branching carrier `ℕ`). -/
abbrev InfNNFSentenceOmega (L : Language.{u, v}) := InfNNF L ℕ Empty 0

namespace InfNNF

variable {L : Language.{u, v}} {κ : Type uκ} {μ : Type uι} {α : Type u'} {n : ℕ}

instance : Inhabited (InfNNF L κ α n) := ⟨.falsum⟩
instance : Bot (InfNNF L κ α n) := ⟨.falsum⟩
instance : Top (InfNNF L κ α n) := ⟨.verum⟩
instance : Min (InfNNF L κ α n) := ⟨.inf⟩
instance : Max (InfNNF L κ α n) := ⟨.sup⟩

/-- Realization of an infinitary NNF formula in an `L`-structure `M`. -/
def Realize {M : Type w} [L.Structure M] :
    ∀ {n : ℕ}, InfNNF L κ α n → (α → M) → (Fin n → M) → Prop
  | _, .falsum, _, _ => False
  | _, .verum, _, _ => True
  | _, .equal t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .notEqual t₁ t₂, v, xs => t₁.realize (Sum.elim v xs) ≠ t₂.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs => Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .notRel R ts, v, xs => ¬Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .inf φ ψ, v, xs => φ.Realize v xs ∧ ψ.Realize v xs
  | _, .sup φ ψ, v, xs => φ.Realize v xs ∨ ψ.Realize v xs
  | _, .iInf φs, v, xs => ∀ i : κ, (φs i).Realize v xs
  | _, .iSup φs, v, xs => ∃ i : κ, (φs i).Realize v xs
  | _, .all φ, v, xs => ∀ a : M, φ.Realize v (Fin.snoc xs a)
  | _, .ex φ, v, xs => ∃ a : M, φ.Realize v (Fin.snoc xs a)

section RealizeSimp

variable {M : Type w} [L.Structure M] {v : α → M} {xs : Fin n → M}

@[simp, grind =]
theorem realize_falsum : (.falsum : InfNNF L κ α n).Realize v xs ↔ False := Iff.rfl

@[simp, grind =]
theorem realize_verum : (.verum : InfNNF L κ α n).Realize v xs ↔ True := Iff.rfl

@[simp, grind =]
theorem realize_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (InfNNF.equal t₁ t₂ : InfNNF L κ α n).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem realize_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (InfNNF.notEqual t₁ t₂ : InfNNF L κ α n).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≠ t₂.realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem realize_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (InfNNF.rel R ts : InfNNF L κ α n).Realize v xs ↔
      Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem realize_notRel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (InfNNF.notRel R ts : InfNNF L κ α n).Realize v xs ↔
      ¬Structure.RelMap R fun i ↦ (ts i).realize (Sum.elim v xs) := Iff.rfl

@[simp, grind =]
theorem realize_inf (φ ψ : InfNNF L κ α n) :
    (φ.inf ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := Iff.rfl

@[simp, grind =]
theorem realize_sup (φ ψ : InfNNF L κ α n) :
    (φ.sup ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := Iff.rfl

@[simp, grind =]
theorem realize_iInf (φs : κ → InfNNF L κ α n) :
    (InfNNF.iInf φs).Realize v xs ↔ ∀ i : κ, (φs i).Realize v xs := Iff.rfl

@[simp, grind =]
theorem realize_iSup (φs : κ → InfNNF L κ α n) :
    (InfNNF.iSup φs).Realize v xs ↔ ∃ i : κ, (φs i).Realize v xs := Iff.rfl

@[simp, grind =]
theorem realize_all (φ : InfNNF L κ α (n + 1)) :
    φ.all.Realize v xs ↔ ∀ a : M, φ.Realize v (Fin.snoc xs a) := Iff.rfl

@[simp, grind =]
theorem realize_ex (φ : InfNNF L κ α (n + 1)) :
    φ.ex.Realize v xs ↔ ∃ a : M, φ.Realize v (Fin.snoc xs a) := Iff.rfl

end RealizeSimp

/-- De Morgan negation of an infinitary NNF formula. -/
def neg : ∀ {n : ℕ}, InfNNF L κ α n → InfNNF L κ α n
  | _, .falsum => .verum
  | _, .verum => .falsum
  | _, .equal t₁ t₂ => .notEqual t₁ t₂
  | _, .notEqual t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .notRel R ts
  | _, .notRel R ts => .rel R ts
  | _, .inf φ ψ => (neg φ).sup (neg ψ)
  | _, .sup φ ψ => (neg φ).inf (neg ψ)
  | _, .iInf φs => .iSup fun i ↦ neg (φs i)
  | _, .iSup φs => .iInf fun i ↦ neg (φs i)
  | _, .all φ => (neg φ).ex
  | _, .ex φ => (neg φ).all

@[simp, grind =]
theorem neg_neg : ∀ {n : ℕ} (φ : InfNNF L κ α n), φ.neg.neg = φ
  | _, .falsum => rfl
  | _, .verum => rfl
  | _, .equal _ _ => rfl
  | _, .notEqual _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .notRel _ _ => rfl
  | _, .inf φ ψ => by simp [neg, neg_neg φ, neg_neg ψ]
  | _, .sup φ ψ => by simp [neg, neg_neg φ, neg_neg ψ]
  | _, .iInf φs => by simp [neg, fun i ↦ neg_neg (φs i)]
  | _, .iSup φs => by simp [neg, fun i ↦ neg_neg (φs i)]
  | _, .all φ => by simp [neg, neg_neg φ]
  | _, .ex φ => by simp [neg, neg_neg φ]

@[simp, grind =]
theorem realize_neg {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : InfNNF L κ α n) (v : α → M) (xs : Fin n → M),
      φ.neg.Realize v xs ↔ ¬φ.Realize v xs
  | _, .falsum, _, _ => by simp [neg]
  | _, .verum, _, _ => by simp [neg]
  | _, .equal _ _, _, _ => by simp [neg]
  | _, .notEqual _ _, _, _ => by simp [neg]
  | _, .rel _ _, _, _ => by simp [neg]
  | _, .notRel _ _, _, _ => by simp [neg]
  | _, .inf φ ψ, v, xs => by
    simp only [neg, realize_sup, realize_neg φ, realize_neg ψ, realize_inf, not_and_or]
  | _, .sup φ ψ, v, xs => by
    simp only [neg, realize_inf, realize_neg φ, realize_neg ψ, realize_sup, not_or]
  | _, .iInf φs, v, xs => by
    simp only [neg, realize_iSup, realize_iInf, fun i ↦ realize_neg (φs i) v xs, not_forall]
  | _, .iSup φs, v, xs => by
    simp only [neg, realize_iInf, realize_iSup, fun i ↦ realize_neg (φs i) v xs, not_exists]
  | _, .all φ, v, xs => by
    simp only [neg, realize_ex, realize_neg φ, realize_all, not_forall]
  | _, .ex φ, v, xs => by
    simp only [neg, realize_all, realize_neg φ, realize_ex, not_exists]

/-- Quantifier rank of an infinitary NNF formula, valued in `Ordinal.{uκ}`. -/
noncomputable def qrank : ∀ {n : ℕ}, InfNNF L κ α n → Ordinal.{uκ}
  | _, .falsum => 0
  | _, .verum => 0
  | _, .equal _ _ => 0
  | _, .notEqual _ _ => 0
  | _, .rel _ _ => 0
  | _, .notRel _ _ => 0
  | _, .inf φ ψ => max φ.qrank ψ.qrank
  | _, .sup φ ψ => max φ.qrank ψ.qrank
  | _, .iInf φs => ⨆ i : κ, (φs i).qrank
  | _, .iSup φs => ⨆ i : κ, (φs i).qrank
  | _, .all φ => Order.succ φ.qrank
  | _, .ex φ => Order.succ φ.qrank

section QrankSimp

@[simp, grind =] theorem qrank_falsum : (.falsum : InfNNF L κ α n).qrank = 0 := rfl
@[simp, grind =] theorem qrank_verum : (.verum : InfNNF L κ α n).qrank = 0 := rfl
@[simp, grind =] theorem qrank_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (InfNNF.equal t₁ t₂ : InfNNF L κ α n).qrank = 0 := rfl
@[simp, grind =] theorem qrank_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (InfNNF.notEqual t₁ t₂ : InfNNF L κ α n).qrank = 0 := rfl
@[simp, grind =] theorem qrank_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (InfNNF.rel R ts : InfNNF L κ α n).qrank = 0 := rfl
@[simp, grind =] theorem qrank_notRel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (InfNNF.notRel R ts : InfNNF L κ α n).qrank = 0 := rfl
@[simp, grind =] theorem qrank_inf (φ ψ : InfNNF L κ α n) :
    (φ.inf ψ).qrank = max φ.qrank ψ.qrank := rfl
@[simp, grind =] theorem qrank_sup (φ ψ : InfNNF L κ α n) :
    (φ.sup ψ).qrank = max φ.qrank ψ.qrank := rfl
@[simp, grind =] theorem qrank_iInf (φs : κ → InfNNF L κ α n) :
    (InfNNF.iInf φs).qrank = ⨆ i : κ, (φs i).qrank := rfl
@[simp, grind =] theorem qrank_iSup (φs : κ → InfNNF L κ α n) :
    (InfNNF.iSup φs).qrank = ⨆ i : κ, (φs i).qrank := rfl
@[simp, grind =] theorem qrank_all (φ : InfNNF L κ α (n + 1)) :
    φ.all.qrank = Order.succ φ.qrank := rfl
@[simp, grind =] theorem qrank_ex (φ : InfNNF L κ α (n + 1)) :
    φ.ex.qrank = Order.succ φ.qrank := rfl

end QrankSimp

@[simp, grind =]
theorem qrank_neg : ∀ {n : ℕ} (φ : InfNNF L κ α n), φ.neg.qrank = φ.qrank
  | _, .falsum => rfl
  | _, .verum => rfl
  | _, .equal _ _ => rfl
  | _, .notEqual _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .notRel _ _ => rfl
  | _, .inf φ ψ => by simp [neg, qrank_neg φ, qrank_neg ψ]
  | _, .sup φ ψ => by simp [neg, qrank_neg φ, qrank_neg ψ]
  | _, .iInf φs => by simp [neg, fun i ↦ qrank_neg (φs i)]
  | _, .iSup φs => by simp [neg, fun i ↦ qrank_neg (φs i)]
  | _, .all φ => by simp [neg, qrank_neg φ]
  | _, .ex φ => by simp [neg, qrank_neg φ]

/-- Predicate asserting that an infinitary NNF formula is positive (no negated atomic literals
`notEqual` or `notRel`). -/
def IsPositive : ∀ {n : ℕ}, InfNNF L κ α n → Prop
  | _, .falsum => True
  | _, .verum => True
  | _, .equal _ _ => True
  | _, .notEqual _ _ => False
  | _, .rel _ _ => True
  | _, .notRel _ _ => False
  | _, .inf φ ψ => φ.IsPositive ∧ ψ.IsPositive
  | _, .sup φ ψ => φ.IsPositive ∧ ψ.IsPositive
  | _, .iInf φs => ∀ i : κ, (φs i).IsPositive
  | _, .iSup φs => ∀ i : κ, (φs i).IsPositive
  | _, .all φ => φ.IsPositive
  | _, .ex φ => φ.IsPositive

/-- Predicate asserting that an infinitary NNF formula contains no universal quantifiers (`∀`). -/
def IsExistential : ∀ {n : ℕ}, InfNNF L κ α n → Prop
  | _, .falsum => True
  | _, .verum => True
  | _, .equal _ _ => True
  | _, .notEqual _ _ => True
  | _, .rel _ _ => True
  | _, .notRel _ _ => True
  | _, .inf φ ψ => φ.IsExistential ∧ ψ.IsExistential
  | _, .sup φ ψ => φ.IsExistential ∧ ψ.IsExistential
  | _, .iInf φs => ∀ i : κ, (φs i).IsExistential
  | _, .iSup φs => ∀ i : κ, (φs i).IsExistential
  | _, .all _ => False
  | _, .ex φ => φ.IsExistential

/-- Predicate asserting that an infinitary NNF formula contains no existential quantifiers
(`∃`). -/
def IsUniversal : ∀ {n : ℕ}, InfNNF L κ α n → Prop
  | _, .falsum => True
  | _, .verum => True
  | _, .equal _ _ => True
  | _, .notEqual _ _ => True
  | _, .rel _ _ => True
  | _, .notRel _ _ => True
  | _, .inf φ ψ => φ.IsUniversal ∧ ψ.IsUniversal
  | _, .sup φ ψ => φ.IsUniversal ∧ ψ.IsUniversal
  | _, .iInf φs => ∀ i : κ, (φs i).IsUniversal
  | _, .iSup φs => ∀ i : κ, (φs i).IsUniversal
  | _, .all φ => φ.IsUniversal
  | _, .ex _ => False

/-- Predicate asserting that an infinitary NNF formula is quantifier-free (`IsExistential` and
`IsUniversal`). -/
def IsPropositional (φ : InfNNF L κ α n) : Prop := φ.IsExistential ∧ φ.IsUniversal

/-- Convert an infinitary NNF formula into `TauCeti`'s `FirstOrder.Language.BoundedFormulaInf`. -/
def toBoundedFormulaInf : ∀ {n : ℕ}, InfNNF L κ α n → L.BoundedFormulaInf κ α n
  | _, .falsum => .falsum
  | _, .verum => ⊤
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .notEqual t₁ t₂ => (BoundedFormulaInf.equal t₁ t₂).not
  | _, .rel R ts => .rel R ts
  | _, .notRel R ts => (BoundedFormulaInf.rel R ts).not
  | _, .inf φ ψ => φ.toBoundedFormulaInf ⊓ ψ.toBoundedFormulaInf
  | _, .sup φ ψ => φ.toBoundedFormulaInf ⊔ ψ.toBoundedFormulaInf
  | _, .iInf φs => .iInf fun i ↦ (φs i).toBoundedFormulaInf
  | _, .iSup φs => .iSup fun i ↦ (φs i).toBoundedFormulaInf
  | _, .all φ => φ.toBoundedFormulaInf.all
  | _, .ex φ => φ.toBoundedFormulaInf.ex

@[simp, grind =]
theorem realize_toBoundedFormulaInf {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (φ : InfNNF L κ α n) (v : α → M) (xs : Fin n → M),
      φ.toBoundedFormulaInf.Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _, _ => by simp [toBoundedFormulaInf]
  | _, .verum, _, _ => by simp [toBoundedFormulaInf]
  | _, .equal _ _, _, _ => by simp [toBoundedFormulaInf]
  | _, .notEqual _ _, _, _ => by simp [toBoundedFormulaInf]
  | _, .rel _ _, _, _ => by simp [toBoundedFormulaInf]
  | _, .notRel _ _, _, _ => by simp [toBoundedFormulaInf]
  | _, .inf φ ψ, v, xs => by
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_inf, realize_inf,
      realize_toBoundedFormulaInf φ v xs, realize_toBoundedFormulaInf ψ v xs]
  | _, .sup φ ψ, v, xs => by
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_sup, realize_sup,
      realize_toBoundedFormulaInf φ v xs, realize_toBoundedFormulaInf ψ v xs]
  | _, .iInf φs, v, xs => by
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_iInf, realize_iInf,
      fun i ↦ realize_toBoundedFormulaInf (φs i) v xs]
  | _, .iSup φs, v, xs => by
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_iSup, realize_iSup,
      fun i ↦ realize_toBoundedFormulaInf (φs i) v xs]
  | _, .all φ, v, xs => by
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_all, realize_all,
      realize_toBoundedFormulaInf φ v]
  | _, .ex φ, v, xs => by
    simp only [toBoundedFormulaInf, BoundedFormulaInf.realize_ex, realize_ex,
      realize_toBoundedFormulaInf φ v]

@[simp, grind =]
theorem qrank_toBoundedFormulaInf :
    ∀ {n : ℕ} (φ : InfNNF L κ α n),
      φ.toBoundedFormulaInf.qrank = φ.qrank
  | _, .falsum => by simp [toBoundedFormulaInf]
  | _, .verum => by simp [toBoundedFormulaInf]
  | _, .equal _ _ => by simp [toBoundedFormulaInf]
  | _, .notEqual _ _ => by simp [toBoundedFormulaInf]
  | _, .rel _ _ => by simp [toBoundedFormulaInf]
  | _, .notRel _ _ => by simp [toBoundedFormulaInf]
  | _, .inf φ ψ => by
    simp [toBoundedFormulaInf, BoundedFormulaInf.inf_def, qrank_toBoundedFormulaInf φ,
      qrank_toBoundedFormulaInf ψ]
  | _, .sup φ ψ => by
    simp [toBoundedFormulaInf, BoundedFormulaInf.sup_def, qrank_toBoundedFormulaInf φ,
      qrank_toBoundedFormulaInf ψ]
  | _, .iInf φs => by
    simp [toBoundedFormulaInf, fun i ↦ qrank_toBoundedFormulaInf (φs i)]
  | _, .iSup φs => by
    simp [toBoundedFormulaInf, fun i ↦ qrank_toBoundedFormulaInf (φs i)]
  | _, .all φ => by
    simp [toBoundedFormulaInf, qrank_toBoundedFormulaInf φ]
  | _, .ex φ => by
    simp [toBoundedFormulaInf, qrank_toBoundedFormulaInf φ]

end InfNNF

namespace InfNNFSentence

/-- Realization of an infinitary NNF sentence in an `L`-structure `M`. -/
def Realize {L : Language.{u, v}} {κ : Type uκ} (φ : InfNNFSentence L κ)
    (M : Type w) [L.Structure M] : Prop :=
  InfNNF.Realize (M := M) φ Empty.elim Fin.elim0

/-- Definitional unfolding of `InfNNFSentence.Realize`. -/
theorem realize_def {L : Language.{u, v}} {κ : Type uκ} (φ : InfNNFSentence L κ)
    (M : Type w) [L.Structure M] :
    φ.Realize M ↔ InfNNF.Realize (M := M) φ Empty.elim Fin.elim0 := Iff.rfl

/-- `InfNNFSentence.Realize` agrees with `TauCeti`'s `SentenceInf.Realize` under
`toBoundedFormulaInf`. -/
@[simp, grind =]
theorem realize_toBoundedFormulaInf {L : Language.{u, v}} {κ : Type uκ}
    (φ : InfNNFSentence L κ) (M : Type w) [L.Structure M] :
    SentenceInf.Realize φ.toBoundedFormulaInf M ↔ φ.Realize M := by
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def, InfNNFSentence.realize_def,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
    InfNNF.realize_toBoundedFormulaInf (M := M) φ Empty.elim Fin.elim0

end InfNNFSentence

namespace BoundedFormulaInf

/-- Polarity-indexed conversion of a `FirstOrder.Language.BoundedFormulaInf` into an
infinitary NNF formula `InfNNF`. -/
def toInfNNF {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} :
    Bool → ∀ {n : ℕ}, L.BoundedFormulaInf κ α n → InfNNF L κ α n
  | true, _, .falsum => .falsum
  | false, _, .falsum => .verum
  | true, _, .equal t₁ t₂ => .equal t₁ t₂
  | false, _, .equal t₁ t₂ => .notEqual t₁ t₂
  | true, _, .rel R ts => .rel R ts
  | false, _, .rel R ts => .notRel R ts
  | true, _, .imp φ ψ => (toInfNNF false φ).sup (toInfNNF true ψ)
  | false, _, .imp φ ψ => (toInfNNF true φ).inf (toInfNNF false ψ)
  | true, _, .all φ => (toInfNNF true φ).all
  | false, _, .all φ => (toInfNNF false φ).ex
  | true, _, .iSup φs => .iSup fun i ↦ toInfNNF true (φs i)
  | false, _, .iSup φs => .iInf fun i ↦ toInfNNF false (φs i)
  | true, _, .iInf φs => .iInf fun i ↦ toInfNNF true (φs i)
  | false, _, .iInf φs => .iSup fun i ↦ toInfNNF false (φs i)

@[simp, grind =]
theorem realize_toInfNNF {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} {M : Type w}
    [L.Structure M] :
    ∀ (b : Bool) {n : ℕ} (φ : L.BoundedFormulaInf κ α n) (v : α → M) (xs : Fin n → M),
      (toInfNNF b φ).Realize v xs ↔ (if b then φ.Realize v xs else ¬φ.Realize v xs)
  | true, _, .falsum, _, _ => by simp [toInfNNF]
  | false, _, .falsum, _, _ => by simp [toInfNNF]
  | true, _, .equal _ _, _, _ => by simp [toInfNNF]
  | false, _, .equal _ _, _, _ => by simp [toInfNNF]
  | true, _, .rel _ _, _, _ => by simp [toInfNNF]
  | false, _, .rel _ _, _, _ => by simp [toInfNNF]
  | true, _, .imp φ ψ, v, xs => by
    simp only [toInfNNF, InfNNF.realize_sup, realize_toInfNNF false φ v xs,
      realize_toInfNNF true ψ v xs, Bool.false_eq_true, ↓reduceIte,
      FirstOrder.Language.BoundedFormulaInf.realize_imp, imp_iff_not_or]
  | false, _, .imp φ ψ, v, xs => by
    simp only [toInfNNF, InfNNF.realize_inf, realize_toInfNNF true φ v xs,
      realize_toInfNNF false ψ v xs, ↓reduceIte, Bool.false_eq_true,
      FirstOrder.Language.BoundedFormulaInf.realize_imp, not_imp]
  | true, _, .all φ, v, xs => by
    simp only [toInfNNF, InfNNF.realize_all, realize_toInfNNF true φ v, ↓reduceIte,
      FirstOrder.Language.BoundedFormulaInf.realize_all]
  | false, _, .all φ, v, xs => by
    simp only [toInfNNF, InfNNF.realize_ex, realize_toInfNNF false φ v, Bool.false_eq_true,
      ↓reduceIte, FirstOrder.Language.BoundedFormulaInf.realize_all, not_forall]
  | true, _, .iSup φs, v, xs => by
    simp only [toInfNNF, InfNNF.realize_iSup, fun i ↦ realize_toInfNNF true (φs i) v xs,
      ↓reduceIte, FirstOrder.Language.BoundedFormulaInf.realize_iSup]
  | false, _, .iSup φs, v, xs => by
    simp only [toInfNNF, InfNNF.realize_iInf, fun i ↦ realize_toInfNNF false (φs i) v xs,
      Bool.false_eq_true, ↓reduceIte,
      FirstOrder.Language.BoundedFormulaInf.realize_iSup, not_exists]
  | true, _, .iInf φs, v, xs => by
    simp only [toInfNNF, InfNNF.realize_iInf, fun i ↦ realize_toInfNNF true (φs i) v xs,
      ↓reduceIte, FirstOrder.Language.BoundedFormulaInf.realize_iInf]
  | false, _, .iInf φs, v, xs => by
    simp only [toInfNNF, InfNNF.realize_iSup, fun i ↦ realize_toInfNNF false (φs i) v xs,
      Bool.false_eq_true, ↓reduceIte,
      FirstOrder.Language.BoundedFormulaInf.realize_iInf, not_forall]

@[simp, grind =]
theorem qrank_toInfNNF {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} :
    ∀ (b : Bool) {n : ℕ} (φ : L.BoundedFormulaInf κ α n),
      (toInfNNF b φ).qrank = φ.qrank
  | true, _, .falsum => by simp [toInfNNF]
  | false, _, .falsum => by simp [toInfNNF]
  | true, _, .equal _ _ => by simp [toInfNNF]
  | false, _, .equal _ _ => by simp [toInfNNF]
  | true, _, .rel _ _ => by simp [toInfNNF]
  | false, _, .rel _ _ => by simp [toInfNNF]
  | true, _, .imp φ ψ => by
    simp [toInfNNF, qrank_toInfNNF false φ, qrank_toInfNNF true ψ]
  | false, _, .imp φ ψ => by
    simp [toInfNNF, qrank_toInfNNF true φ, qrank_toInfNNF false ψ]
  | true, _, .all φ => by simp [toInfNNF, qrank_toInfNNF true φ]
  | false, _, .all φ => by simp [toInfNNF, qrank_toInfNNF false φ]
  | true, _, .iSup φs => by simp [toInfNNF, fun i ↦ qrank_toInfNNF true (φs i)]
  | false, _, .iSup φs => by simp [toInfNNF, fun i ↦ qrank_toInfNNF false (φs i)]
  | true, _, .iInf φs => by simp [toInfNNF, fun i ↦ qrank_toInfNNF true (φs i)]
  | false, _, .iInf φs => by simp [toInfNNF, fun i ↦ qrank_toInfNNF false (φs i)]

end BoundedFormulaInf

section FinitaryToInf

/-- Embed a canonical first-order NNF formula into `InfNNF` over any branching carrier `κ`. -/
def nnfToInfNNF {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} :
    ∀ {n : ℕ}, NNFFormula L α n → InfNNF L κ α n
  | _, .top => .verum
  | _, .bot => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .notEqual t₁ t₂ => .notEqual t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .negRel R ts => .notRel R ts
  | _, .and φ ψ => (nnfToInfNNF φ).inf (nnfToInfNNF ψ)
  | _, .or φ ψ => (nnfToInfNNF φ).sup (nnfToInfNNF ψ)
  | _, .all φ => (nnfToInfNNF φ).all
  | _, .ex φ => (nnfToInfNNF φ).ex

@[simp, grind =]
theorem nnfToInfNNF_neg {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} :
    ∀ {n : ℕ} (φ : NNFFormula L α n),
      (nnfToInfNNF (κ := κ) φ.neg) = (nnfToInfNNF (κ := κ) φ).neg
  | _, .top => rfl
  | _, .bot => rfl
  | _, .equal _ _ => rfl
  | _, .notEqual _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .negRel _ _ => rfl
  | _, .and φ ψ => by
    simp [NNFFormula.neg_and, nnfToInfNNF, InfNNF.neg, nnfToInfNNF_neg φ, nnfToInfNNF_neg ψ]
  | _, .or φ ψ => by
    simp [NNFFormula.neg_or, nnfToInfNNF, InfNNF.neg, nnfToInfNNF_neg φ, nnfToInfNNF_neg ψ]
  | _, .all φ => by simp [NNFFormula.neg_all, nnfToInfNNF, InfNNF.neg, nnfToInfNNF_neg φ]
  | _, .ex φ => by simp [NNFFormula.neg_ex, nnfToInfNNF, InfNNF.neg, nnfToInfNNF_neg φ]

@[simp, grind =]
theorem realize_nnfToInfNNF {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} {M : Type w}
    [L.Structure M] :
    ∀ {n : ℕ} (φ : NNFFormula L α n) (v : α → M) (xs : Fin n → M),
      (nnfToInfNNF (κ := κ) φ).Realize v xs ↔ nnfRealize φ v xs
  | _, .top, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .equal _ _, _, _ => Iff.rfl
  | _, .notEqual _ _, _, _ => Iff.rfl
  | _, .rel _ _, _, _ => Iff.rfl
  | _, .negRel _ _, _, _ => Iff.rfl
  | _, .and φ ψ, v, xs => by
    simp [nnfToInfNNF, realize_nnfToInfNNF φ v xs, realize_nnfToInfNNF ψ v xs]
  | _, .or φ ψ, v, xs => by
    simp [nnfToInfNNF, realize_nnfToInfNNF φ v xs, realize_nnfToInfNNF ψ v xs]
  | _, .all φ, v, xs => by simp [nnfToInfNNF, realize_nnfToInfNNF φ v]
  | _, .ex φ, v, xs => by simp [nnfToInfNNF, realize_nnfToInfNNF φ v]

@[simp, grind =]
theorem qrank_nnfToInfNNF {L : Language.{u, v}} {κ : Type uκ} {α : Type u'} :
    ∀ {n : ℕ} (φ : NNFFormula L α n),
      (nnfToInfNNF (κ := κ) φ).qrank = (φ.quantifierRank : Ordinal.{uκ})
  | _, .top => by simp [nnfToInfNNF]
  | _, .bot => by simp [nnfToInfNNF]
  | _, .equal _ _ => by simp [nnfToInfNNF]
  | _, .notEqual _ _ => by simp [nnfToInfNNF]
  | _, .rel _ _ => by simp [nnfToInfNNF]
  | _, .negRel _ _ => by simp [nnfToInfNNF]
  | _, .and φ ψ => by
    rw [nnfToInfNNF, InfNNF.qrank_inf, qrank_nnfToInfNNF φ, qrank_nnfToInfNNF ψ,
      NNFFormula.quantifierRank_and]
    exact (Monotone.map_max fun _ _ h ↦ Nat.cast_le.mpr h).symm
  | _, .or φ ψ => by
    rw [nnfToInfNNF, InfNNF.qrank_sup, qrank_nnfToInfNNF φ, qrank_nnfToInfNNF ψ,
      NNFFormula.quantifierRank_or]
    exact (Monotone.map_max fun _ _ h ↦ Nat.cast_le.mpr h).symm
  | _, .all φ => by
    simp [nnfToInfNNF, qrank_nnfToInfNNF φ, Order.succ_eq_add_one]
  | _, .ex φ => by
    simp [nnfToInfNNF, qrank_nnfToInfNNF φ, Order.succ_eq_add_one]

end FinitaryToInf

/-! ### Language maps on NNF formulas -/

namespace LHom

/-- Transport a canonical first-order NNF formula along a language homomorphism `g : L →ᴸ L'`. -/
def onNNFFormula {L : Language.{u, v}} {L' : Language.{u', v'}} (g : L →ᴸ L')
    {α : Type u''} : ∀ {n : ℕ}, NNFFormula L α n → NNFFormula L' α n
  | _, .top => .top
  | _, .bot => .bot
  | _, .equal t₁ t₂ => .equal (g.onTerm t₁) (g.onTerm t₂)
  | _, .notEqual t₁ t₂ => .notEqual (g.onTerm t₁) (g.onTerm t₂)
  | _, .rel R ts => .rel (g.onRelation R) fun i ↦ g.onTerm (ts i)
  | _, .negRel R ts => .negRel (g.onRelation R) fun i ↦ g.onTerm (ts i)
  | _, .and φ ψ => (onNNFFormula g φ).and (onNNFFormula g ψ)
  | _, .or φ ψ => (onNNFFormula g φ).or (onNNFFormula g ψ)
  | _, .all φ => (onNNFFormula g φ).all
  | _, .ex φ => (onNNFFormula g φ).ex

@[simp, grind =]
theorem realize_onNNFFormula {L : Language.{u, v}} {L' : Language.{u', v'}}
    (g : L →ᴸ L') {α : Type u''} {M : Type w} {instM : L.Structure M} [instM' : L'.Structure M]
    [@LHom.IsExpansionOn L L' g M instM instM'] :
    ∀ {n : ℕ} (φ : NNFFormula L α n) (v : α → M) (xs : Fin n → M),
      nnfRealize (onNNFFormula g φ) v xs ↔ nnfRealize φ v xs
  | _, .top, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .equal _ _, _, _ => by simp [onNNFFormula, LHom.realize_onTerm]
  | _, .notEqual _ _, _, _ => by simp [onNNFFormula, LHom.realize_onTerm]
  | _, .rel _ _, _, _ => by simp [onNNFFormula, LHom.realize_onTerm, g.map_onRelation]
  | _, .negRel _ _, _, _ => by simp [onNNFFormula, LHom.realize_onTerm, g.map_onRelation]
  | _, .and φ ψ, v, xs => by
    simp [onNNFFormula, realize_onNNFFormula g φ v xs, realize_onNNFFormula g ψ v xs]
  | _, .or φ ψ, v, xs => by
    simp [onNNFFormula, realize_onNNFFormula g φ v xs, realize_onNNFFormula g ψ v xs]
  | _, .all φ, v, xs => by simp [onNNFFormula, realize_onNNFFormula g φ v]
  | _, .ex φ, v, xs => by simp [onNNFFormula, realize_onNNFFormula g φ v]

/-- Transport an infinitary NNF formula along a language homomorphism `g : L →ᴸ L'`. -/
def onInfNNF {L : Language.{u, v}} {L' : Language.{u', v'}} (g : L →ᴸ L')
    {κ : Type uκ} {α : Type u''} : ∀ {n : ℕ}, InfNNF L κ α n → InfNNF L' κ α n
  | _, .falsum => .falsum
  | _, .verum => .verum
  | _, .equal t₁ t₂ => .equal (g.onTerm t₁) (g.onTerm t₂)
  | _, .notEqual t₁ t₂ => .notEqual (g.onTerm t₁) (g.onTerm t₂)
  | _, .rel R ts => .rel (g.onRelation R) fun i ↦ g.onTerm (ts i)
  | _, .notRel R ts => .notRel (g.onRelation R) fun i ↦ g.onTerm (ts i)
  | _, .inf φ ψ => (onInfNNF g φ).inf (onInfNNF g ψ)
  | _, .sup φ ψ => (onInfNNF g φ).sup (onInfNNF g ψ)
  | _, .iInf φs => .iInf fun i ↦ onInfNNF g (φs i)
  | _, .iSup φs => .iSup fun i ↦ onInfNNF g (φs i)
  | _, .all φ => (onInfNNF g φ).all
  | _, .ex φ => (onInfNNF g φ).ex

@[simp, grind =]
theorem realize_onInfNNF {L : Language.{u, v}} {L' : Language.{u', v'}}
    (g : L →ᴸ L') {κ : Type uκ} {α : Type u''} {M : Type w}
    {instM : L.Structure M} [instM' : L'.Structure M]
    [@LHom.IsExpansionOn L L' g M instM instM'] :
    ∀ {n : ℕ} (φ : InfNNF L κ α n) (v : α → M) (xs : Fin n → M),
      (onInfNNF g φ).Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .verum, _, _ => Iff.rfl
  | _, .equal _ _, _, _ => by simp [onInfNNF, LHom.realize_onTerm]
  | _, .notEqual _ _, _, _ => by simp [onInfNNF, LHom.realize_onTerm]
  | _, .rel _ _, _, _ => by simp [onInfNNF, LHom.realize_onTerm, g.map_onRelation]
  | _, .notRel _ _, _, _ => by simp [onInfNNF, LHom.realize_onTerm, g.map_onRelation]
  | _, .inf φ ψ, v, xs => by
    simp [onInfNNF, realize_onInfNNF g φ v xs, realize_onInfNNF g ψ v xs]
  | _, .sup φ ψ, v, xs => by
    simp [onInfNNF, realize_onInfNNF g φ v xs, realize_onInfNNF g ψ v xs]
  | _, .iInf φs, v, xs => by
    simp [onInfNNF, fun i ↦ realize_onInfNNF g (φs i) v xs]
  | _, .iSup φs, v, xs => by
    simp [onInfNNF, fun i ↦ realize_onInfNNF g (φs i) v xs]
  | _, .all φ, v, xs => by simp [onInfNNF, realize_onInfNNF g φ v]
  | _, .ex φ, v, xs => by simp [onInfNNF, realize_onInfNNF g φ v]

@[simp, grind =]
theorem qrank_onInfNNF {L : Language.{u, v}} {L' : Language.{u', v'}}
    (g : L →ᴸ L') {κ : Type uκ} {α : Type u''} :
    ∀ {n : ℕ} (φ : InfNNF L κ α n), (onInfNNF g φ).qrank = φ.qrank
  | _, .falsum => rfl
  | _, .verum => rfl
  | _, .equal _ _ => rfl
  | _, .notEqual _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .notRel _ _ => rfl
  | _, .inf φ ψ => by simp [onInfNNF, qrank_onInfNNF g φ, qrank_onInfNNF g ψ]
  | _, .sup φ ψ => by simp [onInfNNF, qrank_onInfNNF g φ, qrank_onInfNNF g ψ]
  | _, .iInf φs => by simp [onInfNNF, fun i ↦ qrank_onInfNNF g (φs i)]
  | _, .iSup φs => by simp [onInfNNF, fun i ↦ qrank_onInfNNF g (φs i)]
  | _, .all φ => by simp [onInfNNF, qrank_onInfNNF g φ]
  | _, .ex φ => by simp [onInfNNF, qrank_onInfNNF g φ]

end LHom

end Papers.arxiv_2212_01658
