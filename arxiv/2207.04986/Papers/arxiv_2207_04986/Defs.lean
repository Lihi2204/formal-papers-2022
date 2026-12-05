module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Counting
public import CslibFrontier.Logics.FirstOrder.Locality.Gaifman
public import Mathlib.Data.Set.Card
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Order-Invariance in `FO²` and `C²` (`arXiv:2207.04986`)

This module defines the foundational mathematical carriers and logical notions from Section 2
(`sec:prelim`) and Section 3 (`sec:defneigh`, `sec:orders`) of Julien Grange,
*"Order-Invariance in the Two-Variable Fragment of First-Order Logic"* (`arXiv:2207.04986`).

## Main definitions

* `FinStruct`, `HasDegreeLe`, `HasBoundedDegree`: finite structures over a signature `L` and
  bounded-degree classes via `Cslib.Logic.FO.Locality.gaifmanGraph`.
* `withOrder`, `orderedStructure`, `FinStruct.withLinearOrder`: expansion of `L` by a binary
  order relation symbol `<` interpreted by a strict linear order.
* `relLang`, `relStruct`, `ofRelFormula`: relationalization replacing constant symbols of `L`
  by unary predicates while preserving first-order truth, quantifier rank, and Gaifman graphs.
* `ConstGenFormula`, `FO2Formula`, `C2Formula`: two-variable first-order and counting formulas
  over signatures with both relation and constant symbols, reusing `Cslib.Logic.FO.FiniteVariable`
  quantifiers (`ExistentialQuant`, `CountingQuant`), with `RealizeOpt` and `SentenceRealize`
  supporting both nonempty and empty structures.
* `IsOrderInvariantOn`, `IsOrderInvariant`, `FODefinableOn`, `OIFO2DefinableOn`,
  `OIC2DefinableOn`, `FOEquiv`, `FO2Equiv`, `C2Equiv`, `OIFO2Equiv`, `OIC2Equiv`: definability
  and similarity relations.
* `ConstPartialIso`, `IsOrderedEnvIso`, `OrderedEnvEquiv`: atomic types (with constants) and
  ordered `r`-environment isomorphisms.

## Main results

* `realize_ofRelFormula`, `quantifierRank_ofRelFormula`, `gaifmanGraph_relStruct`: exact
  correspondence between `L` and `relLang L`.
* `FO2Formula.realize_toFormula`, `FO2Formula.quantifierRank_toFormula`: embedding of `FO²`
  into Mathlib's `FirstOrder.Language.Formula`.
* `IsOrderedEnvIso.eqOn_ball`: uniqueness of ordered environment isomorphisms on finite balls.
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable Cslib.Logic.FO.Locality

universe u v w w' w''

/-! ### Relation-and-constant signatures and finite bounded-degree structures -/

/-- A first-order signature composed solely of relation and constant symbols (no function symbols
of arity `≥ 1`), matching Section 2.1 of `arXiv:2207.04986`. -/
def IsRelConstLanguage (L : Language.{u, v}) : Prop :=
  ∀ n : ℕ, IsEmpty (L.Functions (n + 1))

/-- Every relational language is in particular a relation-and-constant language. -/
theorem isRelConstLanguage_of_isRelational (L : Language.{u, v}) [L.IsRelational] :
    IsRelConstLanguage L :=
  fun _ => inferInstance

/-- A finite `L`-structure with domain in universe `w`. -/
structure FinStruct (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Underlying domain of the structure. -/
  carrier : Type w
  /-- Finiteness of the domain. -/
  finite : Finite carrier
  /-- Interpretation of the signature `L`. -/
  str : L.Structure carrier

instance instFiniteFinStructCarrier {L : Language.{u, v}} (A : FinStruct.{u, v, w} L) :
    Finite A.carrier :=
  A.finite

instance instStructureFinStructCarrier {L : Language.{u, v}} (A : FinStruct.{u, v, w} L) :
    L.Structure A.carrier :=
  A.str

/-- Every finite type admits a strict linear order. -/
theorem exists_linearOrder_of_finite (α : Type w) [Finite α] : Nonempty (LinearOrder α) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨LinearOrder.lift' e e.injective⟩

/-- The Gaifman graph of a finite `L`-structure has maximum degree at most `d`. -/
def HasDegreeLe {L : Language.{u, v}} (d : ℕ) (A : FinStruct.{u, v, w} L) : Prop :=
  ∀ a : A.carrier, ((gaifmanGraph L A.carrier).neighborSet a).ncard ≤ d

/-- A class of finite `L`-structures has bounded degree if there is a uniform bound `d` on the
maximum degree of every structure in the class. -/
def HasBoundedDegree {L : Language.{u, v}} (C : Set (FinStruct.{u, v, w} L)) : Prop :=
  ∃ d : ℕ, ∀ A ∈ C, HasDegreeLe d A

/-! ### Order expansion `Σ ∪ {<}` -/

/-- Relation symbols of `L` expanded by a fresh binary relation symbol `<`. -/
inductive OrderRel (L : Language.{u, v}) : ℕ → Type v
  /-- A relation symbol from the base signature `L`. -/
  | base {n : ℕ} (R : L.Relations n) : OrderRel L n
  /-- The fresh strict linear order symbol `<`. -/
  | lt : OrderRel L 2

/-- The signature `L ∪ {<}` obtained by adding a single binary order symbol to `L`. -/
@[expose] def withOrder (L : Language.{u, v}) : Language.{u, v} where
  Functions := L.Functions
  Relations := OrderRel L

/-- The `(withOrder L)`-structure obtained by equipping an `L`-structure `M` with a strict linear
order `lo`. -/
@[instance_reducible]
def orderedStructure {L : Language.{u, v}} {M : Type w} [L.Structure M] (lo : LinearOrder M) :
    (withOrder L).Structure M where
  funMap f x := Structure.funMap (L := L) f x
  RelMap
    | .base R, x => Structure.RelMap (L := L) R x
    | .lt, x => lo.lt (x 0) (x 1)

/-- Equip a finite `L`-structure with a strict linear order to obtain a
`FinStruct (withOrder L)`. -/
@[expose] def FinStruct.withLinearOrder {L : Language.{u, v}} (A : FinStruct.{u, v, w} L)
    (lo : LinearOrder A.carrier) : FinStruct.{u, v, w} (withOrder L) where
  carrier := A.carrier
  finite := A.finite
  str := orderedStructure lo

theorem orderedStructure_funMap {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (lo : LinearOrder M) {n : ℕ} (f : L.Functions n) (x : Fin n → M) :
    @Structure.funMap (withOrder L) M (orderedStructure lo) n f x =
      Structure.funMap (L := L) f x := by
  rfl

theorem orderedStructure_relMap_base {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (lo : LinearOrder M) {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    @Structure.RelMap (withOrder L) M (orderedStructure lo) n (OrderRel.base R) x ↔
      Structure.RelMap (L := L) R x := by
  rfl

theorem orderedStructure_relMap_lt {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (lo : LinearOrder M) (x : Fin 2 → M) :
    @Structure.RelMap (withOrder L) M (orderedStructure lo) 2 OrderRel.lt x ↔
      lo.lt (x 0) (x 1) := by
  rfl

/-! ### Relationalization bridge `relLang L` -/

/-- Relation symbols of the relationalized language `relLang L`: all relations of `L` together
with a unary predicate `const c` marking the interpretation of each constant symbol `c`. -/
inductive RelLangRel (L : Language.{u, v}) : ℕ → Type (max u v)
  /-- An original relation symbol of `L`. -/
  | orig {n : ℕ} (R : L.Relations n) : RelLangRel L n
  /-- A unary predicate `P_c(x) ↔ x = c` for a constant symbol `c` of `L`. -/
  | const (c : L.Constants) : RelLangRel L 1

/-- The purely relational language replacing each constant symbol of `L` by a unary predicate. -/
@[expose] def relLang (L : Language.{u, v}) : Language.{0, max u v} where
  Functions _ := PEmpty
  Relations := RelLangRel L

/-- `relLang L` is purely relational. -/
instance relLang_isRelational (L : Language.{u, v}) : (relLang L).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- If `L` has finitely many relation and constant symbols, `relLang L` has finitely many relation
symbols. -/
instance relLang_finite_relations (L : Language.{u, v}) [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] : Finite (Σ l, (relLang L).Relations l) := by
  let e : (Σ l, (relLang L).Relations l) ≃ (Σ l, L.Relations l) ⊕ L.Constants :=
    { toFun
        | ⟨l, .orig R⟩ => Sum.inl ⟨l, R⟩
        | ⟨1, .const c⟩ => Sum.inr c
      invFun
        | Sum.inl ⟨l, R⟩ => ⟨l, .orig R⟩
        | Sum.inr c => ⟨1, .const c⟩
      left_inv := by rintro ⟨_, _ | _⟩ <;> rfl
      right_inv := by rintro (⟨_, _⟩ | _) <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- The `(relLang L)`-structure induced by an `L`-structure `M`. -/
@[instance_reducible]
def relStruct (L : Language.{u, v}) (M : Type w) [L.Structure M] : (relLang L).Structure M where
  funMap f := PEmpty.elim f
  RelMap
    | .orig R, x => Structure.RelMap (L := L) R x
    | .const c, x => x 0 = Structure.funMap (L := L) c Fin.elim0

/-- View a finite `L`-structure as a finite `(relLang L)`-structure. -/
def FinStruct.toRelStruct {L : Language.{u, v}} (A : FinStruct.{u, v, w} L) :
    FinStruct.{0, max u v, w} (relLang L) where
  carrier := A.carrier
  finite := A.finite
  str := relStruct L A.carrier

theorem relStruct_relMap_orig {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    @Structure.RelMap (relLang L) M (relStruct L M) n (RelLangRel.orig R) x ↔
      Structure.RelMap (L := L) R x := by
  rfl

theorem relStruct_relMap_const {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (c : L.Constants) (x : Fin 1 → M) :
    @Structure.RelMap (relLang L) M (relStruct L M) 1 (RelLangRel.const c) x ↔
      x 0 = Structure.funMap (L := L) c Fin.elim0 := by
  rfl

/-- Replacing constant symbols by unary predicates leaves the Gaifman graph unchanged. -/
theorem gaifmanGraph_relStruct (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @gaifmanGraph (relLang L) M (relStruct L M) = gaifmanGraph L M := by
  let _ := relStruct L M
  ext x y
  rw [gaifmanGraph_adj, gaifmanGraph_adj]
  constructor
  · rintro ⟨hne, l, R, t, hR, ⟨i, rfl⟩, j, rfl⟩
    cases R with
    | orig R' => exact ⟨hne, l, R', t, hR, ⟨i, rfl⟩, j, rfl⟩
    | const c =>
      have hij : i = j := Subsingleton.elim i j
      exact absurd (congrArg t hij) hne
  · rintro ⟨hne, l, R, t, hR, ⟨i, rfl⟩, j, rfl⟩
    exact ⟨hne, l, RelLangRel.orig R, t, hR, ⟨i, rfl⟩, j, rfl⟩

/-- Balls in `relStruct L M` coincide with balls in `M`. -/
theorem ball_relStruct (L : Language.{u, v}) {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → M) (r : ℕ) :
    @ball (relLang L) M (relStruct L M) k a r = ball L a r := by
  ext x
  simp only [mem_ball, gaifmanGraph_relStruct]

/-- Translate a term of `relLang L` into a term of `L`. -/
def ofRelTerm {L : Language.{u, v}} {α : Type*} : (relLang L).Term α → L.Term α
  | .var a => .var a
  | .func f _ => PEmpty.elim f

/-- Translate a bounded formula of `relLang L` into a bounded formula of `L` by expanding
`const c (t)` as `t = c`. -/
def ofRelFormula {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, (relLang L).BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (ofRelTerm t₁) (ofRelTerm t₂)
  | _, .rel (.orig R) ts => .rel R fun i => ofRelTerm (ts i)
  | _, .rel (.const c) ts => .equal (ofRelTerm (ts 0)) (.func c Fin.elim0)
  | _, .imp φ ψ => .imp (ofRelFormula φ) (ofRelFormula ψ)
  | _, .all φ => .all (ofRelFormula φ)

theorem realize_ofRelTerm {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    (v : α → M) (t : (relLang L).Term α) :
    (ofRelTerm t).realize v = @Term.realize (relLang L) M (relStruct L M) α v t := by
  cases t with
  | var a => rfl
  | func f _ => exact PEmpty.elim f

/-- Translating from `relLang L` back to `L` preserves truth in every `L`-structure. -/
theorem realize_ofRelFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*} :
    ∀ {n : ℕ} (φ : (relLang L).BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (ofRelFormula φ).Realize v xs ↔
        @BoundedFormula.Realize (relLang L) M (relStruct L M) α n φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [ofRelFormula, BoundedFormula.Realize, realize_ofRelTerm]
  | _, .rel (.orig R) ts, v, xs => by
    simp only [ofRelFormula, BoundedFormula.Realize, realize_ofRelTerm]
    rfl
  | _, .rel (.const c) ts, v, xs => by
    simp only [ofRelFormula, BoundedFormula.Realize, Term.realize, realize_ofRelTerm]
    have h0 : (fun i : Fin 0 => Term.realize (L := L) (Sum.elim v xs) (Fin.elim0 i)) =
        Fin.elim0 := funext fun i => i.elim0
    rw [h0]
    rfl
  | _, .imp φ ψ, v, xs => by
    simp only [ofRelFormula, BoundedFormula.Realize]
    exact imp_congr (realize_ofRelFormula φ v xs) (realize_ofRelFormula ψ v xs)
  | _, .all φ, v, xs => by
    simp only [ofRelFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a => realize_ofRelFormula φ v (Fin.snoc xs a)

/-- Translating from `relLang L` back to `L` preserves quantifier rank. -/
theorem quantifierRank_ofRelFormula {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ} (φ : (relLang L).BoundedFormula α n),
      quantifierRank (ofRelFormula φ) = quantifierRank φ
  | _, .falsum => by simp only [ofRelFormula, quantifierRank_falsum]
  | _, .equal _ _ => by simp only [ofRelFormula, quantifierRank_equal]
  | _, .rel (.orig R) ts => by
    rw [ofRelFormula, quantifierRank_rel]
    exact (quantifierRank_rel (L := relLang L) (RelLangRel.orig R) ts).symm
  | _, .rel (.const c) ts => by
    rw [ofRelFormula, quantifierRank_equal]
    exact (quantifierRank_rel (L := relLang L) (RelLangRel.const c) ts).symm
  | _, .imp φ ψ => by
    simp only [ofRelFormula, quantifierRank_imp, quantifierRank_ofRelFormula φ,
      quantifierRank_ofRelFormula ψ]
  | _, .all φ => by
    simp only [ofRelFormula, quantifierRank_all, quantifierRank_ofRelFormula φ]

/-! ### Finite-variable syntax with constants (`FO²` and `C²`) -/

/-- Atomic arguments in a `k`-variable formula over a relation-and-constant signature `L`:
either a variable index `i : Fin k` or a constant symbol `c : L.Constants`. -/
abbrev VarOrConst (L : Language.{u, v}) (k : ℕ) : Type u :=
  Fin k ⊕ L.Constants

/-- Evaluate a variable-or-constant term under a total assignment `a : Fin k → M`. -/
def evalVarOrConst {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → M) : VarOrConst L k → M
  | .inl i => a i
  | .inr c => Structure.funMap c Fin.elim0

@[simp]
theorem evalVarOrConst_inl {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → M) (i : Fin k) : evalVarOrConst (L := L) a (.inl i) = a i := by rfl

@[simp]
theorem evalVarOrConst_inr {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → M) (c : L.Constants) :
    evalVarOrConst (L := L) a (.inr c) = Structure.funMap (L := L) c Fin.elim0 := by rfl

/-- Evaluate a variable-or-constant term under a partial assignment `a : Fin k → Option M`. -/
def evalVarOrConstOpt {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → Option M) : VarOrConst L k → Option M
  | .inl i => a i
  | .inr c => some (Structure.funMap c Fin.elim0)

@[simp]
theorem evalVarOrConstOpt_some {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → M) (t : VarOrConst L k) :
    evalVarOrConstOpt (fun i => some (a i)) t = some (evalVarOrConst a t) := by
  cases t <;> rfl

/-- `k`-variable formulas with quantifier kind `Q` over a relation-and-constant signature `L`,
extending `Cslib.Logic.FO.FiniteVariable.GenFormula` with constant symbols in atomic formulas. -/
inductive ConstGenFormula (Q : Type) (L : Language.{u, v}) (k : ℕ) : Type (max u v)
  /-- Falsity `⊥`. -/
  | falsum : ConstGenFormula Q L k
  /-- Equality `t₁ = t₂` between variables or constants. -/
  | equal (t₁ t₂ : VarOrConst L k) : ConstGenFormula Q L k
  /-- Relation symbol `R` applied to variables or constants. -/
  | rel {l : ℕ} (R : L.Relations l) (f : Fin l → VarOrConst L k) : ConstGenFormula Q L k
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : ConstGenFormula Q L k) : ConstGenFormula Q L k
  /-- Single-variable quantification `q xᵢ φ`. -/
  | quant (q : Q) (i : Fin k) (φ : ConstGenFormula Q L k) : ConstGenFormula Q L k

/-- Formulas of two-variable first-order logic `FO²(L)`. -/
abbrev FO2Formula (L : Language.{u, v}) : Type (max u v) :=
  ConstGenFormula ExistentialQuant L 2

/-- Formulas of two-variable first-order logic with counting quantifiers `C²(L)`. -/
abbrev C2Formula (L : Language.{u, v}) : Type (max u v) :=
  ConstGenFormula CountingQuant L 2

namespace ConstGenFormula

variable {Q : Type} {L : Language.{u, v}} {k : ℕ}

/-- Negation `¬φ`. -/
def not (φ : ConstGenFormula Q L k) : ConstGenFormula Q L k :=
  imp φ falsum

/-- Existential quantification `∃ xᵢ φ`. -/
def ex [ExQuantTag Q] (i : Fin k) (φ : ConstGenFormula Q L k) : ConstGenFormula Q L k :=
  quant ExQuantTag.exQuant i φ

/-- Universal quantification `∀ xᵢ φ`. -/
def all [ExQuantTag Q] (i : Fin k) (φ : ConstGenFormula Q L k) : ConstGenFormula Q L k :=
  (ex i φ.not).not

/-- Truth under a partial assignment `a : Fin k → Option M` (allowing evaluation of sentences on
empty structures as well as nonempty structures). -/
def RealizeOpt {M : Type w} [L.Structure M] [Quantifier Q M] :
    ConstGenFormula Q L k → (Fin k → Option M) → Prop
  | falsum, _ => False
  | equal t₁ t₂, a =>
    ∃ x y : M, evalVarOrConstOpt a t₁ = some x ∧ evalVarOrConstOpt a t₂ = some y ∧ x = y
  | rel R f, a =>
    ∃ t : Fin _ → M, (∀ j, evalVarOrConstOpt a (f j) = some (t j)) ∧ Structure.RelMap R t
  | imp φ ψ, a => φ.RealizeOpt a → ψ.RealizeOpt a
  | quant q i φ, a =>
    Quantifier.eval q fun c : M => φ.RealizeOpt (Function.update a i (some c))

/-- Truth under a total assignment `a : Fin k → M`. -/
def Realize {M : Type w} [L.Structure M] [Quantifier Q M] :
    ConstGenFormula Q L k → (Fin k → M) → Prop
  | falsum, _ => False
  | equal t₁ t₂, a => evalVarOrConst a t₁ = evalVarOrConst a t₂
  | rel R f, a => Structure.RelMap R (evalVarOrConst a ∘ f)
  | imp φ ψ, a => φ.Realize a → ψ.Realize a
  | quant q i φ, a => Quantifier.eval q fun c : M => φ.Realize (Function.update a i c)

@[simp] theorem realize_falsum {M : Type w} [L.Structure M] [Quantifier Q M] (a : Fin k → M) :
    (falsum : ConstGenFormula Q L k).Realize a ↔ False := by rfl

@[simp] theorem realize_equal {M : Type w} [L.Structure M] [Quantifier Q M]
    (t₁ t₂ : VarOrConst L k) (a : Fin k → M) :
    (equal t₁ t₂ : ConstGenFormula Q L k).Realize a ↔
      evalVarOrConst a t₁ = evalVarOrConst a t₂ := by rfl

@[simp] theorem realize_rel {M : Type w} [L.Structure M] [Quantifier Q M] {l : ℕ}
    (R : L.Relations l) (f : Fin l → VarOrConst L k) (a : Fin k → M) :
    (rel R f : ConstGenFormula Q L k).Realize a ↔
      Structure.RelMap R (evalVarOrConst a ∘ f) := by rfl

@[simp] theorem realize_imp {M : Type w} [L.Structure M] [Quantifier Q M]
    (φ ψ : ConstGenFormula Q L k) (a : Fin k → M) :
    (imp φ ψ).Realize a ↔ (φ.Realize a → ψ.Realize a) := by rfl

@[simp] theorem realize_quant {M : Type w} [L.Structure M] [Quantifier Q M]
    (q : Q) (i : Fin k) (φ : ConstGenFormula Q L k) (a : Fin k → M) :
    (quant q i φ).Realize a ↔
      Quantifier.eval q fun c : M => φ.Realize (Function.update a i c) := by rfl

@[simp] theorem realize_not {M : Type w} [L.Structure M] [Quantifier Q M]
    (φ : ConstGenFormula Q L k) (a : Fin k → M) :
    φ.not.Realize a ↔ ¬ φ.Realize a := by rfl

@[simp] theorem realize_ex {M : Type w} [L.Structure M] [Quantifier Q M]
    [ExQuantTag Q] [LawfulExQuant Q M] (i : Fin k) (φ : ConstGenFormula Q L k) (a : Fin k → M) :
    (ex i φ).Realize a ↔ ∃ c : M, φ.Realize (Function.update a i c) :=
  (realize_quant _ i φ a).trans (LawfulExQuant.eval_exQuant _)

@[simp] theorem realize_all {M : Type w} [L.Structure M] [Quantifier Q M]
    [ExQuantTag Q] [LawfulExQuant Q M] (i : Fin k) (φ : ConstGenFormula Q L k) (a : Fin k → M) :
    (all i φ).Realize a ↔ ∀ c : M, φ.Realize (Function.update a i c) := by
  simp only [all, realize_not, realize_ex, not_exists, not_not]

/-- Truth of a formula (typically a sentence) in a structure `M` starting with all variables
unbound. -/
def SentenceRealize {M : Type w} [L.Structure M] [Quantifier Q M]
    (φ : ConstGenFormula Q L k) : Prop :=
  φ.RealizeOpt (M := M) (fun _ => none)

/-- On a total assignment `some ∘ a`, `RealizeOpt` agrees with `Realize`. -/
theorem realizeOpt_some {M : Type w} [L.Structure M] [Quantifier Q M] :
    ∀ (φ : ConstGenFormula Q L k) (a : Fin k → M),
      φ.RealizeOpt (fun i => some (a i)) ↔ φ.Realize a
  | falsum, _ => Iff.rfl
  | equal t₁ t₂, a => by
    simp only [RealizeOpt, Realize, evalVarOrConstOpt_some, Option.some.injEq]
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      exact hx.trans (hxy.trans hy.symm)
    · intro h
      exact ⟨evalVarOrConst a t₁, evalVarOrConst a t₂, rfl, rfl, h⟩
  | rel R f, a => by
    simp only [RealizeOpt, Realize, evalVarOrConstOpt_some, Option.some.injEq]
    constructor
    · rintro ⟨t, ht, hR⟩
      have hteq : t = evalVarOrConst a ∘ f := funext fun j => (ht j).symm
      exact hteq ▸ hR
    · intro hR
      exact ⟨evalVarOrConst a ∘ f, fun _ => rfl, hR⟩
  | imp φ ψ, a =>
    imp_congr (realizeOpt_some φ a) (realizeOpt_some ψ a)
  | quant q i φ, a => by
    simp only [RealizeOpt, Realize]
    refine Quantifier.eval_congr q fun c => ?_
    have hupd : Function.update (fun j => some (a j)) i (some c) =
        fun j => some (Function.update a i c j) := by
      funext j
      by_cases hji : j = i <;> simp [hji]
    rw [hupd, realizeOpt_some]

/-- Quantifier rank of a `ConstGenFormula`. -/
def quantifierRank : ConstGenFormula Q L k → ℕ
  | falsum => 0
  | equal _ _ => 0
  | rel _ _ => 0
  | imp φ ψ => max φ.quantifierRank ψ.quantifierRank
  | quant _ _ φ => φ.quantifierRank + 1

@[simp] theorem quantifierRank_falsum :
    (falsum : ConstGenFormula Q L k).quantifierRank = 0 := by rfl
@[simp] theorem quantifierRank_equal (t₁ t₂ : VarOrConst L k) :
    (equal t₁ t₂ : ConstGenFormula Q L k).quantifierRank = 0 := by rfl
@[simp] theorem quantifierRank_rel {l : ℕ} (R : L.Relations l) (f : Fin l → VarOrConst L k) :
    (rel R f : ConstGenFormula Q L k).quantifierRank = 0 := by rfl
@[simp] theorem quantifierRank_imp (φ ψ : ConstGenFormula Q L k) :
    (imp φ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by rfl
@[simp] theorem quantifierRank_quant (q : Q) (i : Fin k) (φ : ConstGenFormula Q L k) :
    (quant q i φ).quantifierRank = φ.quantifierRank + 1 := by rfl
@[simp] theorem quantifierRank_not (φ : ConstGenFormula Q L k) :
    φ.not.quantifierRank = φ.quantifierRank := by
  simp only [not, quantifierRank_imp, quantifierRank_falsum, Nat.max_zero]
@[simp] theorem quantifierRank_ex [ExQuantTag Q] (i : Fin k) (φ : ConstGenFormula Q L k) :
    (ex i φ).quantifierRank = φ.quantifierRank + 1 := by rfl

/-- Free variables of a `ConstGenFormula`. -/
def freeVars : ConstGenFormula Q L k → Finset (Fin k)
  | falsum => ∅
  | equal t₁ t₂ =>
    (match t₁ with | .inl i => {i} | .inr _ => ∅) ∪
    (match t₂ with | .inl j => {j} | .inr _ => ∅)
  | rel _ f =>
    Finset.univ.biUnion fun j => match f j with | .inl i => {i} | .inr _ => ∅
  | imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | quant _ i φ => φ.freeVars.erase i

@[simp] theorem freeVars_falsum : (falsum : ConstGenFormula Q L k).freeVars = ∅ := by rfl
@[simp] theorem freeVars_imp (φ ψ : ConstGenFormula Q L k) :
    (imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_quant (q : Q) (i : Fin k) (φ : ConstGenFormula Q L k) :
    (quant q i φ).freeVars = φ.freeVars.erase i := by rfl
@[simp] theorem freeVars_not (φ : ConstGenFormula Q L k) : φ.not.freeVars = φ.freeVars := by
  simp only [not, freeVars_imp, freeVars_falsum, Finset.union_empty]
@[simp] theorem freeVars_ex [ExQuantTag Q] (i : Fin k) (φ : ConstGenFormula Q L k) :
    (ex i φ).freeVars = φ.freeVars.erase i := by rfl
@[simp] theorem freeVars_rel_inl {l : ℕ} (R : L.Relations l) (f : Fin l → Fin k) :
    (rel R (fun j => .inl (f j)) : ConstGenFormula Q L k).freeVars = Finset.univ.image f := by
  ext x; simp [freeVars, eq_comm]

/-- A `ConstGenFormula` is a sentence if it has no free variables. -/
def IsSentence (φ : ConstGenFormula Q L k) : Prop :=
  φ.freeVars = ∅

theorem isSentence_iff (φ : ConstGenFormula Q L k) : φ.IsSentence ↔ φ.freeVars = ∅ := by rfl

/-- Truth under `RealizeOpt` depends only on the values assigned to free variables. -/
theorem realizeOpt_congr {M : Type w} [L.Structure M] [Quantifier Q M]
    {φ : ConstGenFormula Q L k} {a a' : Fin k → Option M}
    (h : ∀ i ∈ φ.freeVars, a i = a' i) :
    φ.RealizeOpt a ↔ φ.RealizeOpt a' := by
  induction φ generalizing a a' with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    have ht₁ : evalVarOrConstOpt a t₁ = evalVarOrConstOpt a' t₁ := by
      cases t₁ with
      | inl i => exact h i (by simp [freeVars])
      | inr c => rfl
    have ht₂ : evalVarOrConstOpt a t₂ = evalVarOrConstOpt a' t₂ := by
      cases t₂ with
      | inl j => exact h j (by simp [freeVars])
      | inr c => rfl
    simp only [RealizeOpt, ht₁, ht₂]
  | rel R f =>
    have hf : ∀ j, evalVarOrConstOpt a (f j) = evalVarOrConstOpt a' (f j) := by
      intro j
      cases hfj : f j with
      | inl i =>
        refine h i ?_
        simp only [freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, by simp [hfj]⟩
      | inr c => rfl
    simp only [RealizeOpt, hf]
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ fun i hi => h i (Finset.mem_union_left _ hi))
      (ihψ fun i hi => h i (Finset.mem_union_right _ hi))
  | quant q i φ ih =>
    refine Quantifier.eval_congr q fun c => ih fun j hj => ?_
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, h j (Finset.mem_erase.mpr ⟨hji, hj⟩)]

/-- For a sentence on any structure with a total assignment `a`, `SentenceRealize` agrees with
`Realize a`. -/
theorem sentenceRealize_iff_realize {M : Type w} [L.Structure M] [Quantifier Q M]
    {φ : ConstGenFormula Q L k} (hφ : φ.IsSentence) (a : Fin k → M) :
    φ.SentenceRealize (M := M) ↔ φ.Realize a := by
  rw [SentenceRealize, ← realizeOpt_some]
  exact realizeOpt_congr fun i hi => by rw [hφ] at hi; exact absurd hi (Finset.notMem_empty _)

/-- Embed `Cslib.Logic.FO.FiniteVariable.GenFormula` (without constants) into `ConstGenFormula`. -/
def ofCslibGenFormula : GenFormula Q L k → ConstGenFormula Q L k
  | .falsum => .falsum
  | .equal i j => .equal (.inl i) (.inl j)
  | .rel R f => .rel R (fun t => .inl (f t))
  | .imp φ ψ => .imp (ofCslibGenFormula φ) (ofCslibGenFormula ψ)
  | .quant q i φ => .quant q i (ofCslibGenFormula φ)

/-- Embedding from `Cslib.Logic.FO.FiniteVariable.GenFormula` preserves truth. -/
theorem realize_ofCslibGenFormula {M : Type w} [L.Structure M] [Quantifier Q M]
    (φ : GenFormula Q L k) (a : Fin k → M) :
    (ofCslibGenFormula φ).Realize a ↔ φ.Realize a := by
  induction φ generalizing a with
  | falsum => simp [ofCslibGenFormula]
  | equal i j => simp [ofCslibGenFormula]
  | rel R f => simp [ofCslibGenFormula]; rfl
  | imp φ ψ ihφ ihψ => simp [ofCslibGenFormula, ihφ, ihψ]
  | quant q i φ ih =>
    simp only [ofCslibGenFormula, realize_quant, GenFormula.realize_quant]
    exact Quantifier.eval_congr q fun c => ih _

/-- Embedding from `Cslib.Logic.FO.FiniteVariable.GenFormula` preserves quantifier rank. -/
theorem quantifierRank_ofCslibGenFormula (φ : GenFormula Q L k) :
    (ofCslibGenFormula φ).quantifierRank = φ.quantifierRank := by
  induction φ with
  | falsum => simp [ofCslibGenFormula]
  | equal _ _ => simp [ofCslibGenFormula]
  | rel _ _ => simp [ofCslibGenFormula]
  | imp φ ψ ihφ ihψ => simp [ofCslibGenFormula, ihφ, ihψ]
  | quant q i φ ih => simp [ofCslibGenFormula, ih]

/-- Embedding from `Cslib.Logic.FO.FiniteVariable.GenFormula` preserves free variables. -/
theorem freeVars_ofCslibGenFormula (φ : GenFormula Q L k) :
    (ofCslibGenFormula φ).freeVars = φ.freeVars := by
  induction φ with
  | falsum => simp [ofCslibGenFormula]
  | equal i j => ext x; simp [ofCslibGenFormula, freeVars]
  | rel R f => ext x; simp [ofCslibGenFormula]
  | imp φ ψ ihφ ihψ => simp [ofCslibGenFormula, ihφ, ihψ]
  | quant q i φ ih => simp [ofCslibGenFormula, ih]

/-- Structure isomorphisms preserve `SentenceRealize` for every `ConstGenFormula` whose
quantifier is preserved by bijections. -/
theorem sentenceRealize_iff_of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Quantifier Q M] [Quantifier Q N]
    (hQ : ∀ (q : Q) (e : M ≃ N) (pM : M → Prop) (pN : N → Prop),
      (∀ c, pM c ↔ pN (e c)) → (Quantifier.eval q pM ↔ Quantifier.eval q pN))
    (e : M ≃[L] N) (φ : ConstGenFormula Q L k) :
    φ.SentenceRealize (M := M) ↔ φ.SentenceRealize (M := N) := by
  have hconst : ∀ c : L.Constants,
      Structure.funMap (L := L) (M := N) c Fin.elim0 =
        e (Structure.funMap (L := L) (M := M) c Fin.elim0) := by
    intro c
    have hcomp : (⇑e ∘ Fin.elim0 : Fin 0 → N) = Fin.elim0 := funext fun i => i.elim0
    simpa only [hcomp] using (e.map_fun c Fin.elim0).symm
  have hgen : ∀ (ψ : ConstGenFormula Q L k) (a : Fin k → Option M),
      ψ.RealizeOpt a ↔ ψ.RealizeOpt (fun i => (a i).map e) := by
    intro ψ
    induction ψ with
    | falsum => intro _; exact Iff.rfl
    | equal t₁ t₂ =>
      intro a
      have heval : ∀ t : VarOrConst L k,
          evalVarOrConstOpt (fun i => (a i).map e) t = (evalVarOrConstOpt a t).map e := by
        intro t
        cases t with
        | inl i => rfl
        | inr c => simp only [evalVarOrConstOpt, Option.map_some, hconst]
      simp only [RealizeOpt, heval]
      constructor
      · rintro ⟨x, y, hx, hy, rfl⟩
        exact ⟨e x, e x, by simp [hx], by simp [hy], rfl⟩
      · rintro ⟨x', y', hx', hy', rfl⟩
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
        obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.1 hy'
        exact ⟨x, y, hx, hy, e.injective hxy.symm⟩
    | rel R f =>
      intro a
      have heval : ∀ j,
          evalVarOrConstOpt (fun i => (a i).map e) (f j) = (evalVarOrConstOpt a (f j)).map e := by
        intro j
        cases f j with
        | inl i => rfl
        | inr c => simp only [evalVarOrConstOpt, Option.map_some, hconst]
      simp only [RealizeOpt, heval]
      constructor
      · rintro ⟨t, ht, hR⟩
        exact ⟨e ∘ t, fun j => by simp [ht j], (e.map_rel R t).2 hR⟩
      · rintro ⟨t', ht', hR'⟩
        have hpre : ∀ j, ∃ x, evalVarOrConstOpt a (f j) = some x ∧ e x = t' j :=
          fun j => Option.map_eq_some_iff.1 (ht' j)
        choose t ht1 ht2 using hpre
        refine ⟨t, ht1, (e.map_rel R t).1 ?_⟩
        have hcomp : e ∘ t = t' := funext ht2
        rwa [hcomp]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro a
      exact imp_congr (ih₁ a) (ih₂ a)
    | quant q i ψ ih =>
      intro a
      simp only [RealizeOpt]
      refine hQ q e.toEquiv _ _ fun c => ?_
      have hupd : (fun j => (Function.update a i (some c) j).map e) =
          Function.update (fun j => (a j).map e) i (some (e.toEquiv c)) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp; rfl
        · simp [hji]
      rw [← hupd]
      exact ih _
  simpa only [SentenceRealize, Option.map_none] using hgen φ (fun _ => none)

end ConstGenFormula

/-- Maximum counting index appearing in a `C²` formula. -/
def maxCountingIndex {L : Language.{u, v}} : C2Formula L → ℕ
  | .falsum => 0
  | .equal _ _ => 0
  | .rel _ _ => 0
  | .imp φ ψ => max (maxCountingIndex φ) (maxCountingIndex ψ)
  | .quant q _ φ => max q.minCount (maxCountingIndex φ)

@[simp] theorem maxCountingIndex_falsum {L : Language.{u, v}} :
    maxCountingIndex (.falsum : C2Formula L) = 0 := by rfl
@[simp] theorem maxCountingIndex_equal {L : Language.{u, v}} (t₁ t₂ : VarOrConst L 2) :
    maxCountingIndex (.equal t₁ t₂ : C2Formula L) = 0 := by rfl
@[simp] theorem maxCountingIndex_rel {L : Language.{u, v}} {l : ℕ} (R : L.Relations l)
    (f : Fin l → VarOrConst L 2) : maxCountingIndex (.rel R f : C2Formula L) = 0 := by rfl
@[simp] theorem maxCountingIndex_imp {L : Language.{u, v}} (φ ψ : C2Formula L) :
    maxCountingIndex (.imp φ ψ) = max (maxCountingIndex φ) (maxCountingIndex ψ) := by rfl
@[simp] theorem maxCountingIndex_quant {L : Language.{u, v}} (q : CountingQuant) (i : Fin 2)
    (φ : C2Formula L) :
    maxCountingIndex (.quant q i φ) = max q.minCount (maxCountingIndex φ) := by rfl

/-- Counting quantifier `∃^{≥ m} xᵢ φ` in `C²`. -/
def C2Formula.atLeast {L : Language.{u, v}} (m : ℕ) (i : Fin 2) (φ : C2Formula L) : C2Formula L :=
  .quant (.atLeast m) i φ

/-- Translate a `FO²` formula into Mathlib's `L.Formula (Fin 2)`. -/
def FO2Formula.toFormula {L : Language.{u, v}} : FO2Formula L → L.Formula (Fin 2)
  | .falsum => ⊥
  | .equal t₁ t₂ =>
    Term.equal (match t₁ with | .inl i => .var i | .inr c => .func c Fin.elim0)
      (match t₂ with | .inl j => .var j | .inr c => .func c Fin.elim0)
  | .rel R f =>
    R.formula fun t => match f t with | .inl i => .var i | .inr c => .func c Fin.elim0
  | .imp φ ψ => (toFormula φ).imp (toFormula ψ)
  | .quant .ex i φ =>
    (BoundedFormula.relabel
      (fun j : Fin 2 => if j = i then (Sum.inr 0 : Fin 2 ⊕ Fin 1) else Sum.inl j)
      (toFormula φ) : L.BoundedFormula (Fin 2) 1).ex

private theorem toFormula_ex_assignment {M : Type w} (i : Fin 2) (a : Fin 2 → M) (c : M) :
    Sum.elim a (((Fin.snoc (default : Fin 0 → M) c : Fin 1 → M)) ∘ Fin.castAdd 0) ∘
        (fun j : Fin 2 => if j = i then (Sum.inr 0 : Fin 2 ⊕ Fin 1) else Sum.inl j) =
      Function.update a i c := by
  funext j
  by_cases hj : j = i
  · simp only [hj, Function.comp_apply, ↓reduceIte, Sum.elim_inr, Function.update_self]
    rfl
  · simp [hj]

/-- Translation of `FO²` into Mathlib's `L.Formula (Fin 2)` preserves truth. -/
theorem FO2Formula.realize_toFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (φ : FO2Formula L) (a : Fin 2 → M) :
    (FO2Formula.toFormula φ).Realize a ↔ φ.Realize a := by
  induction φ generalizing a with
  | falsum => simp [toFormula, ConstGenFormula.Realize]
  | equal t₁ t₂ =>
    have hconst : ∀ c : L.Constants,
        Structure.funMap (L := L) c (fun i : Fin 0 => Term.realize (L := L) a (Fin.elim0 i)) =
          Structure.funMap (L := L) c Fin.elim0 :=
      fun c => congrArg (Structure.funMap c) (funext fun i => i.elim0)
    cases t₁ <;> cases t₂ <;> simp [toFormula, ConstGenFormula.Realize, evalVarOrConst, hconst]
  | rel R f =>
    simp only [toFormula, ConstGenFormula.Realize, Relations.formula, Formula.Realize]
    have hcomp : (fun t => Term.realize (Sum.elim a (default : Fin 0 → M))
        (Term.relabel (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0)
          (match f t with | .inl i => Term.var i | .inr c => Term.func c Fin.elim0))) =
        evalVarOrConst a ∘ f := by
      funext t
      cases hft : f t with
      | inl i => simp [evalVarOrConst, hft]
      | inr c =>
        simp only [Term.relabel, Term.realize, Function.comp_apply, evalVarOrConst, hft]
        exact congrArg (Structure.funMap c) (funext fun i => i.elim0)
    exact iff_of_eq (congrArg (Structure.RelMap R) hcomp)
  | imp φ ψ ihφ ihψ =>
    simp [toFormula, ConstGenFormula.Realize, ihφ, ihψ]
  | quant q i φ ih =>
    cases q
    rw [ConstGenFormula.Realize, ExistentialQuant.eval_ex, toFormula, Formula.Realize,
      BoundedFormula.realize_ex]
    refine exists_congr fun c => ?_
    rw [BoundedFormula.realize_relabel, toFormula_ex_assignment, ← ih]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Translation of `FO²` into Mathlib's `L.Formula (Fin 2)` preserves quantifier rank. -/
theorem FO2Formula.quantifierRank_toFormula {L : Language.{u, v}} (φ : FO2Formula L) :
    Cslib.Logic.FO.quantifierRank (FO2Formula.toFormula φ) = φ.quantifierRank := by
  induction φ with
  | falsum => simp [toFormula, ConstGenFormula.quantifierRank]
  | equal t₁ t₂ => simp [toFormula, Term.equal, ConstGenFormula.quantifierRank]
  | rel R f =>
    simp [toFormula, Relations.formula, quantifierRank_relations_boundedFormula,
      ConstGenFormula.quantifierRank]
  | imp φ ψ ihφ ihψ => simp [toFormula, ConstGenFormula.quantifierRank, ihφ, ihψ]
  | quant q i φ ih =>
    cases q
    simp [toFormula, ConstGenFormula.quantifierRank, ih]

/-- Embed `FO²` into `C²` via `∃ xᵢ ↦ ∃^{≥ 1} xᵢ`. -/
def FO2Formula.toC2 {L : Language.{u, v}} : FO2Formula L → C2Formula L
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal t₁ t₂
  | .rel R f => .rel R f
  | .imp φ ψ => .imp (FO2Formula.toC2 φ) (FO2Formula.toC2 ψ)
  | .quant .ex i φ => C2Formula.atLeast 1 i (FO2Formula.toC2 φ)

/-- Embedding `FO²` into `C²` preserves `RealizeOpt`. -/
theorem FO2Formula.realizeOpt_toC2 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (φ : FO2Formula L) (a : Fin 2 → Option M) :
    (FO2Formula.toC2 φ).RealizeOpt a ↔ φ.RealizeOpt a := by
  induction φ generalizing a with
  | falsum => exact Iff.rfl
  | equal _ _ => exact Iff.rfl
  | rel _ _ => exact Iff.rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ a) (ihψ a)
  | quant q i φ ih =>
    cases q
    simp only [toC2, C2Formula.atLeast, ConstGenFormula.RealizeOpt, CountingQuant.eval_atLeast,
      ExistentialQuant.eval_ex, Nat.cast_one, Set.one_le_encard_iff_nonempty, Set.Nonempty,
      Set.mem_ofPred_eq, ih]

/-- Embedding `FO²` into `C²` preserves `SentenceRealize`. -/
theorem FO2Formula.sentenceRealize_toC2 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (φ : FO2Formula L) :
    (FO2Formula.toC2 φ).SentenceRealize (M := M) ↔ φ.SentenceRealize (M := M) :=
  FO2Formula.realizeOpt_toC2 φ (fun _ => none)

/-- Embedding `FO²` into `C²` preserves quantifier rank. -/
theorem FO2Formula.quantifierRank_toC2 {L : Language.{u, v}} (φ : FO2Formula L) :
    (FO2Formula.toC2 φ).quantifierRank = φ.quantifierRank := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp φ ψ ihφ ihψ => simp [toC2, ConstGenFormula.quantifierRank, ihφ, ihψ]
  | quant q i φ ih => cases q; simp [toC2, C2Formula.atLeast, ConstGenFormula.quantifierRank, ih]

/-- Embedding `FO²` into `C²` preserves free variables. -/
theorem FO2Formula.freeVars_toC2 {L : Language.{u, v}} (φ : FO2Formula L) :
    (FO2Formula.toC2 φ).freeVars = φ.freeVars := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp φ ψ ihφ ihψ => simp [toC2, ConstGenFormula.freeVars, ihφ, ihψ]
  | quant q i φ ih => cases q; simp [toC2, C2Formula.atLeast, ConstGenFormula.freeVars, ih]

/-- Every counting index in `FO2Formula.toC2 φ` is at most `1`. -/
theorem FO2Formula.maxCountingIndex_toC2_le {L : Language.{u, v}} (φ : FO2Formula L) :
    maxCountingIndex (FO2Formula.toC2 φ) ≤ 1 := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => exact Nat.zero_le 1
  | imp φ ψ ihφ ihψ => exact max_le ihφ ihψ
  | quant q i φ ih => cases q; exact max_le le_rfl ih

/-! ### Order-invariance, logical similarities, and definability -/

/-- A sentence over `withOrder L` is order-invariant on a class `C` of finite `L`-structures if
its truth value on every `A ∈ C` is independent of the chosen strict linear order on `A`. -/
def IsOrderInvariantOn {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M]
    (C : Set (FinStruct.{u, v, w} L)) (φ : ConstGenFormula Q (withOrder L) 2) : Prop :=
  φ.IsSentence ∧ ∀ A ∈ C, ∀ (lo₀ lo₁ : LinearOrder A.carrier),
    (let _ := orderedStructure (L := L) lo₀; φ.SentenceRealize (M := A.carrier)) ↔
      (let _ := orderedStructure (L := L) lo₁; φ.SentenceRealize (M := A.carrier))

/-- A sentence over `withOrder L` is order-invariant if its truth value on every finite
`L`-structure is independent of the chosen strict linear order (Section 2.1 of
`arXiv:2207.04986`). -/
def IsOrderInvariant {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M]
    (φ : ConstGenFormula Q (withOrder L) 2) : Prop :=
  IsOrderInvariantOn (Set.univ : Set (FinStruct.{u, v, w} L)) φ

/-- Order-invariant satisfaction `A ⊨ φ`: `(A, <) ⊨ φ` holds for every strict linear order `<`
on `A`. -/
def OrderInvRealize {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M]
    (A : FinStruct.{u, v, w} L) (φ : ConstGenFormula Q (withOrder L) 2) : Prop :=
  ∀ lo : LinearOrder A.carrier,
    (let _ := orderedStructure (L := L) lo; φ.SentenceRealize (M := A.carrier))

/-- On a structure `A ∈ C`, an order-invariant sentence holds for all linear orders iff it holds
for some linear order. -/
theorem orderInvRealize_iff_exists {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M]
    {C : Set (FinStruct.{u, v, w} L)} {φ : ConstGenFormula Q (withOrder L) 2}
    (hinv : IsOrderInvariantOn C φ) {A : FinStruct.{u, v, w} L} (hA : A ∈ C) :
    OrderInvRealize A φ ↔
      ∃ lo : LinearOrder A.carrier,
        (let _ := orderedStructure (L := L) lo; φ.SentenceRealize (M := A.carrier)) := by
  constructor
  · intro h
    obtain ⟨lo⟩ := exists_linearOrder_of_finite A.carrier
    exact ⟨lo, h lo⟩
  · rintro ⟨lo₀, h₀⟩ lo₁
    exact (hinv.2 A hA lo₀ lo₁).1 h₀

/-- `A` and `B` are `FO`-similar at depth `k` (`A ≡^{FO}_k B`). -/
def FOEquiv {L : Language.{u, v}} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (B : FinStruct.{u, v, w'} L) : Prop :=
  ∀ φ : L.Sentence, quantifierRank φ ≤ k → (A.carrier ⊨ φ ↔ B.carrier ⊨ φ)

theorem foEquiv_iff {L : Language.{u, v}} {k : ℕ} {A : FinStruct.{u, v, w} L}
    {B : FinStruct.{u, v, w'} L} :
    FOEquiv k A B ↔ ∀ φ : L.Sentence, quantifierRank φ ≤ k → (A.carrier ⊨ φ ↔ B.carrier ⊨ φ) := by
  rfl

/-- `A` and `B` are `FO²`-similar at depth `k` (`A ≡^{FO²}_k B`). -/
def FO2Equiv {L : Language.{u, v}} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (B : FinStruct.{u, v, w'} L) : Prop :=
  ∀ φ : FO2Formula L, φ.IsSentence → φ.quantifierRank ≤ k →
    (φ.SentenceRealize (M := A.carrier) ↔ φ.SentenceRealize (M := B.carrier))

theorem fo2Equiv_iff {L : Language.{u, v}} {k : ℕ} {A : FinStruct.{u, v, w} L}
    {B : FinStruct.{u, v, w'} L} :
    FO2Equiv k A B ↔ ∀ φ : FO2Formula L, φ.IsSentence → φ.quantifierRank ≤ k →
      (φ.SentenceRealize (M := A.carrier) ↔ φ.SentenceRealize (M := B.carrier)) := by
  rfl

/-- `A` and `B` are `C²`-similar at quantifier rank `k` and counting index bound `m`
(`A ≡^{C²}_{k, m} B`). -/
def C2Equiv {L : Language.{u, v}} (k m : ℕ) (A : FinStruct.{u, v, w} L)
    (B : FinStruct.{u, v, w'} L) : Prop :=
  ∀ φ : C2Formula L, φ.IsSentence → φ.quantifierRank ≤ k → maxCountingIndex φ ≤ m →
    (φ.SentenceRealize (M := A.carrier) ↔ φ.SentenceRealize (M := B.carrier))

theorem c2Equiv_iff {L : Language.{u, v}} {k m : ℕ} {A : FinStruct.{u, v, w} L}
    {B : FinStruct.{u, v, w'} L} :
    C2Equiv k m A B ↔ ∀ φ : C2Formula L, φ.IsSentence → φ.quantifierRank ≤ k →
      maxCountingIndex φ ≤ m →
      (φ.SentenceRealize (M := A.carrier) ↔ φ.SentenceRealize (M := B.carrier)) := by
  rfl

/-- `A` and `B` are `<-inv FO²`-similar at depth `k` (`A ≡^{<-inv FO²}_k B`). -/
def OIFO2Equiv {L : Language.{u, v}} (k : ℕ) (A B : FinStruct.{u, v, w} L) : Prop :=
  ∀ φ : FO2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ → φ.quantifierRank ≤ k →
    (OrderInvRealize A φ ↔ OrderInvRealize B φ)

theorem oifo2Equiv_iff {L : Language.{u, v}} {k : ℕ} {A B : FinStruct.{u, v, w} L} :
    OIFO2Equiv k A B ↔ ∀ φ : FO2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ →
      φ.quantifierRank ≤ k → (OrderInvRealize A φ ↔ OrderInvRealize B φ) := by
  rfl

/-- `A` and `B` are `<-inv C²`-similar at rank `k` and counting index bound `m`. -/
def OIC2Equiv {L : Language.{u, v}} (k m : ℕ) (A B : FinStruct.{u, v, w} L) : Prop :=
  ∀ φ : C2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ → φ.quantifierRank ≤ k →
    maxCountingIndex φ ≤ m → (OrderInvRealize A φ ↔ OrderInvRealize B φ)

theorem oic2Equiv_iff {L : Language.{u, v}} {k m : ℕ} {A B : FinStruct.{u, v, w} L} :
    OIC2Equiv k m A B ↔ ∀ φ : C2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ →
      φ.quantifierRank ≤ k → maxCountingIndex φ ≤ m →
      (OrderInvRealize A φ ↔ OrderInvRealize B φ) := by
  rfl

/-- A property `P ⊆ C` is definable in first-order logic `FO(L)` on `C`. -/
def FODefinableOn {L : Language.{u, v}} (C P : Set (FinStruct.{u, v, w} L)) : Prop :=
  ∃ φ : L.Sentence, P = {A ∈ C | A.carrier ⊨ φ}

theorem foDefinableOn_iff {L : Language.{u, v}} {C P : Set (FinStruct.{u, v, w} L)} :
    FODefinableOn C P ↔ ∃ φ : L.Sentence, P = {A ∈ C | A.carrier ⊨ φ} := by
  rfl

/-- A property `P ⊆ C` is definable in `<-inv FO²(L)` on `C`. -/
def OIFO2DefinableOn {L : Language.{u, v}} (C P : Set (FinStruct.{u, v, w} L)) : Prop :=
  ∃ φ : FO2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ ∧
    P = {A ∈ C | OrderInvRealize A φ}

theorem oifo2DefinableOn_iff {L : Language.{u, v}} {C P : Set (FinStruct.{u, v, w} L)} :
    OIFO2DefinableOn C P ↔ ∃ φ : FO2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ ∧
      P = {A ∈ C | OrderInvRealize A φ} := by
  rfl

/-- A property `P ⊆ C` is definable in `<-inv C²(L)` on `C`. -/
def OIC2DefinableOn {L : Language.{u, v}} (C P : Set (FinStruct.{u, v, w} L)) : Prop :=
  ∃ φ : C2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ ∧
    P = {A ∈ C | OrderInvRealize A φ}

theorem oic2DefinableOn_iff {L : Language.{u, v}} {C P : Set (FinStruct.{u, v, w} L)} :
    OIC2DefinableOn C P ↔ ∃ φ : C2Formula (withOrder L), IsOrderInvariant.{u, v, w} φ ∧
      P = {A ∈ C | OrderInvRealize A φ} := by
  rfl

/-! ### Atomic types with constants and ordered `r`-environments -/

/-- Partial isomorphism on `k` pebbled variables together with all constant symbols of `L`,
capturing exact equality of atomic types `tp^0(a) = tp^0(b)` in Section 2.1 of
`arXiv:2207.04986`. -/
structure ConstPartialIso (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} (a : Fin k → M) (b : Fin k → N) : Prop where
  /-- Equality between variables and constants is preserved and reflected. -/
  eq_iff : ∀ t₁ t₂ : VarOrConst L k,
    evalVarOrConst a t₁ = evalVarOrConst a t₂ ↔ evalVarOrConst b t₁ = evalVarOrConst b t₂
  /-- Every relation on variables and constants is preserved and reflected. -/
  relMap_iff : ∀ {l : ℕ} (R : L.Relations l) (f : Fin l → VarOrConst L k),
    Structure.RelMap R (evalVarOrConst a ∘ f) ↔ Structure.RelMap R (evalVarOrConst b ∘ f)

theorem ConstPartialIso.refl {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (a : Fin k → M) : ConstPartialIso L a a :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem ConstPartialIso.symm {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} {a : Fin k → M} {b : Fin k → N}
    (h : ConstPartialIso L a b) : ConstPartialIso L b a :=
  ⟨fun t₁ t₂ => (h.eq_iff t₁ t₂).symm, fun R f => (h.relMap_iff R f).symm⟩

theorem ConstPartialIso.trans {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}
    {a : Fin k → M} {b : Fin k → N} {c : Fin k → P}
    (h₁ : ConstPartialIso L a b) (h₂ : ConstPartialIso L b c) : ConstPartialIso L a c :=
  ⟨fun t₁ t₂ => (h₁.eq_iff t₁ t₂).trans (h₂.eq_iff t₁ t₂),
   fun R f => (h₁.relMap_iff R f).trans (h₂.relMap_iff R f)⟩

/-- `h : M → N` is an isomorphism between the ordered `r`-environments of `a` in `(M, loM)` and
of `b` in `(N, loN)`: it is a neighborhood isomorphism of the `r`-balls in `relStruct L` (hence
preserving all relations, constants, and the center `a ↦ b`) that also preserves the strict linear
order on the `r`-ball. -/
structure IsOrderedEnvIso (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (r : ℕ) (loM : LinearOrder M) (loN : LinearOrder N)
    (a : M) (b : N) (h : M → N) : Prop where
  /-- Neighborhood isomorphism on the underlying relationalized `r`-balls. -/
  nbhdIso : @IsNbhdIso (relLang L) M N (relStruct L M) (relStruct L N) 1 r
    (fun _ => a) (fun _ => b) h
  /-- Strict linear order preservation on the `r`-ball. -/
  lt_iff : ∀ x ∈ ball L (fun _ : Fin 1 => a) r, ∀ y ∈ ball L (fun _ : Fin 1 => a) r,
    loM.lt x y ↔ loN.lt (h x) (h y)

/-- Two elements `a` in `(M, loM)` and `b` in `(N, loN)` have the same `r`-environment type
(`env-tp^r_{(M, <_M)}(a) = env-tp^r_{(N, <_N)}(b)`). -/
def OrderedEnvEquiv (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (r : ℕ) (loM : LinearOrder M) (loN : LinearOrder N)
    (a : M) (b : N) : Prop :=
  ∃ h : M → N, IsOrderedEnvIso L r loM loN a b h

namespace IsOrderedEnvIso

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
  [L.Structure M] [L.Structure N] [L.Structure P]

theorem refl (r : ℕ) (loM : LinearOrder M) (a : M) :
    IsOrderedEnvIso L r loM loM a a id :=
  ⟨@IsNbhdIso.refl (relLang L) M (relStruct L M) 1 r (fun _ => a), fun _ _ _ _ => Iff.rfl⟩

theorem symm [Nonempty M] {r : ℕ} {loM : LinearOrder M} {loN : LinearOrder N}
    {a : M} {b : N} {h : M → N} (H : IsOrderedEnvIso L r loM loN a b h) :
    IsOrderedEnvIso L r loN loM b a (Function.invFunOn h (ball L (fun _ : Fin 1 => a) r)) := by
  let _ := relStruct L M
  let _ := relStruct L N
  have hballA : @ball (relLang L) M (relStruct L M) 1 (fun _ => a) r =
      ball L (fun _ : Fin 1 => a) r := ball_relStruct L _ r
  have hballB : @ball (relLang L) N (relStruct L N) 1 (fun _ => b) r =
      ball L (fun _ : Fin 1 => b) r := ball_relStruct L _ r
  have hbij : Set.BijOn h (ball L (fun _ : Fin 1 => a) r) (ball L (fun _ : Fin 1 => b) r) := by
    simpa only [hballA, hballB] using H.nbhdIso.bijOn
  have hinv := hbij.invOn_invFunOn
  refine ⟨?_, fun x hx y hy => ?_⟩
  · have hsym := H.nbhdIso.symm
    simpa only [hballA] using hsym
  · have hxm := (hbij.symm hinv.symm).mapsTo hx
    have hym := (hbij.symm hinv.symm).mapsTo hy
    have hlt := H.lt_iff _ hxm _ hym
    rw [hinv.2 hx, hinv.2 hy] at hlt
    exact hlt.symm

theorem trans {r : ℕ} {loM : LinearOrder M} {loN : LinearOrder N} {loP : LinearOrder P}
    {a : M} {b : N} {c : P} {h₁ : M → N} {h₂ : N → P}
    (H₁ : IsOrderedEnvIso L r loM loN a b h₁) (H₂ : IsOrderedEnvIso L r loN loP b c h₂) :
    IsOrderedEnvIso L r loM loP a c (h₂ ∘ h₁) := by
  let _ := relStruct L M
  let _ := relStruct L N
  let _ := relStruct L P
  have hballA : @ball (relLang L) M (relStruct L M) 1 (fun _ => a) r =
      ball L (fun _ : Fin 1 => a) r := ball_relStruct L _ r
  have hballB : @ball (relLang L) N (relStruct L N) 1 (fun _ => b) r =
      ball L (fun _ : Fin 1 => b) r := ball_relStruct L _ r
  have hmaps : Set.MapsTo h₁ (ball L (fun _ : Fin 1 => a) r) (ball L (fun _ : Fin 1 => b) r) := by
    simpa only [hballA, hballB] using H₁.nbhdIso.bijOn.mapsTo
  exact ⟨H₁.nbhdIso.trans H₂.nbhdIso,
    fun x hx y hy => (H₁.lt_iff x hx y hy).trans (H₂.lt_iff (h₁ x) (hmaps hx) (h₁ y) (hmaps hy))⟩

/-- Restriction of an ordered `r`-environment isomorphism to a smaller radius `d ≤ r`. -/
theorem mono {r d : ℕ} {loM : LinearOrder M} {loN : LinearOrder N} {a : M} {b : N} {h : M → N}
    (H : IsOrderedEnvIso L r loM loN a b h) (hd : d ≤ r) :
    IsOrderedEnvIso L d loM loN a b h := by
  let _ := relStruct L M
  let _ := relStruct L N
  exact ⟨H.nbhdIso.mono hd,
    fun x hx y hy => H.lt_iff x (ball_mono hd hx) y (ball_mono hd hy)⟩

/-- Restriction of an ordered `r`-environment isomorphism to any point `x` within distance `l`
of `a`, with `l + d ≤ r`. -/
theorem restrict {r l d : ℕ} {loM : LinearOrder M} {loN : LinearOrder N}
    {a : M} {b : N} {h : M → N} (H : IsOrderedEnvIso L r loM loN a b h)
    {x : M} (hx : x ∈ ball L (fun _ : Fin 1 => a) l) (hld : l + d ≤ r) :
    IsOrderedEnvIso L d loM loN x (h x) h := by
  let _ := relStruct L M
  let _ := relStruct L N
  have hxrel : x ∈ @ball (relLang L) M (relStruct L M) 1 (fun _ => a) l := by
    rwa [ball_relStruct]
  have hnb := H.nbhdIso.restrict (x := fun _ : Fin 1 => x) (l := l) (d := d)
    (fun _ => hxrel) hld
  have hsub : ball L (fun _ : Fin 1 => x) d ⊆ ball L (fun _ : Fin 1 => a) r :=
    (ball_subset_ball (fun _ => hx)).trans (ball_mono hld)
  exact ⟨hnb, fun u hu v hv => H.lt_iff u (hsub hu) v (hsub hv)⟩

/-- Any two order-preserving bijections between finite linearly ordered sets agree on the whole
domain. -/
private theorem eqOn_of_bijOn_lt_iff {α : Type w} {β : Type w'} [Finite α]
    (loA : LinearOrder α) (loB : LinearOrder β) {s : Set α} {t : Set β}
    {f g : α → β} (hf : Set.BijOn f s t) (hg : Set.BijOn g s t)
    (hflt : ∀ x ∈ s, ∀ y ∈ s, loA.lt x y ↔ loB.lt (f x) (f y))
    (hglt : ∀ x ∈ s, ∀ y ∈ s, loA.lt x y ↔ loB.lt (g x) (g y)) :
    Set.EqOn f g s := by
  classical
  let _ := loA
  let _ := loB
  have hfin : s.Finite := Set.toFinite s
  let S : Finset α := hfin.toFinset
  have hmemS : ∀ x, x ∈ S ↔ x ∈ s := fun x => hfin.mem_toFinset
  intro x hx
  have : Nonempty α := ⟨x⟩
  have hrank : ∀ z ∈ s,
      (S.filter (fun u => u < z)).card = (S.filter (fun u => f u < f z)).card := by
    intro z hz
    congr 1
    ext u
    simp only [Finset.mem_filter, hmemS]
    exact and_congr_right fun hu => hflt u hu z hz
  have hcount : ∀ z ∈ s,
      (S.filter (fun u => f u < f z)).card = (S.filter (fun u => g u < f z)).card := by
    intro z hz
    have hbij : Set.BijOn (fun u => Function.invFunOn g s (f u))
        (↑(S.filter (fun u => f u < f z)) : Set α)
        (↑(S.filter (fun u => g u < f z)) : Set α) := by
      have hinv := hg.invOn_invFunOn
      have hgsym := hg.symm hinv.symm
      refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ heq => ?_, fun v hv => ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, hmemS] at hu ⊢
        have hfu : f u ∈ t := hf.mapsTo hu.1
        refine ⟨hgsym.mapsTo hfu, ?_⟩
        rw [hinv.2 hfu]
        exact hu.2
      · simp only [Finset.mem_coe, Finset.mem_filter, hmemS] at hu₁ hu₂
        dsimp only at heq
        have h1 := hinv.2 (hf.mapsTo hu₁.1)
        have h2 := hinv.2 (hf.mapsTo hu₂.1)
        have hfeq : f u₁ = f u₂ := by rw [← h1, heq, h2]
        exact hf.injOn hu₁.1 hu₂.1 hfeq
      · simp only [Finset.mem_coe, Finset.mem_filter, hmemS] at hv
        obtain ⟨u, hus, hfu⟩ := hf.surjOn (hg.mapsTo hv.1)
        refine ⟨u, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, hmemS]
          exact ⟨hus, hfu.symm ▸ hv.2⟩
        · dsimp only
          rw [hfu]
          exact hinv.1 hv.1
    have hncard := hbij.ncard_eq
    simpa only [Set.ncard_coe_finset] using hncard
  have hfg : (S.filter (fun u => g u < f x)).card = (S.filter (fun u => g u < g x)).card := by
    rw [← hcount x hx, ← hrank x hx]
    congr 1
    ext u
    simp only [Finset.mem_filter, hmemS]
    exact and_congr_right fun hu => hglt u hu x hx
  rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · have hsub : S.filter (fun u => g u < f x) ⊂ S.filter (fun u => g u < g x) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_trans hu.2 hlt⟩
      · obtain ⟨u₀, hu₀s, hgu₀⟩ := hg.surjOn (hf.mapsTo hx)
        have hmemR : u₀ ∈ S.filter (fun u => g u < g x) := by
          simp only [Finset.mem_filter, hmemS]
          exact ⟨hu₀s, hgu₀.symm ▸ hlt⟩
        rw [← heq] at hmemR
        simp only [Finset.mem_filter] at hmemR
        exact lt_irrefl (f x) (hgu₀ ▸ hmemR.2)
    exact absurd hfg (ne_of_lt (Finset.card_lt_card hsub))
  · exact heq
  · have hsub : S.filter (fun u => g u < g x) ⊂ S.filter (fun u => g u < f x) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_trans hu.2 hgt⟩
      · have hmemL : x ∈ S.filter (fun u => g u < f x) := by
          simp only [Finset.mem_filter, hmemS]
          exact ⟨hx, hgt⟩
        rw [← heq] at hmemL
        simp only [Finset.mem_filter] at hmemL
        exact lt_irrefl (g x) hmemL.2
    exact absurd hfg.symm (ne_of_lt (Finset.card_lt_card hsub))

/-- Uniqueness of ordered environment isomorphisms on finite structures (Section 4.4 of
`arXiv:2207.04986`). -/
theorem eqOn_ball [Finite M] {r : ℕ} {loM : LinearOrder M} {loN : LinearOrder N}
    {a : M} {b : N} {h₁ h₂ : M → N}
    (H₁ : IsOrderedEnvIso L r loM loN a b h₁) (H₂ : IsOrderedEnvIso L r loM loN a b h₂) :
    Set.EqOn h₁ h₂ (ball L (fun _ : Fin 1 => a) r) := by
  let _ := relStruct L M
  let _ := relStruct L N
  have hballA : @ball (relLang L) M (relStruct L M) 1 (fun _ => a) r =
      ball L (fun _ : Fin 1 => a) r := ball_relStruct L _ r
  have hballB : @ball (relLang L) N (relStruct L N) 1 (fun _ => b) r =
      ball L (fun _ : Fin 1 => b) r := ball_relStruct L _ r
  have hbij₁ := H₁.nbhdIso.bijOn
  have hbij₂ := H₂.nbhdIso.bijOn
  rw [hballA, hballB] at hbij₁ hbij₂
  exact eqOn_of_bijOn_lt_iff loM loN hbij₁ hbij₂ H₁.lt_iff H₂.lt_iff

end IsOrderedEnvIso

theorem OrderedEnvEquiv.mono {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r d : ℕ} {loM : LinearOrder M} {loN : LinearOrder N}
    {a : M} {b : N} (H : OrderedEnvEquiv L r loM loN a b) (hd : d ≤ r) :
    OrderedEnvEquiv L d loM loN a b :=
  let ⟨h, Hh⟩ := H; ⟨h, Hh.mono hd⟩

theorem OrderedEnvEquiv.symm {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} {loM : LinearOrder M} {loN : LinearOrder N}
    {a : M} {b : N} (H : OrderedEnvEquiv L r loM loN a b) :
    OrderedEnvEquiv L r loN loM b a :=
  have : Nonempty M := ⟨a⟩
  let ⟨_, Hh⟩ := H; ⟨_, Hh.symm⟩

theorem OrderedEnvEquiv.trans {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] {r : ℕ}
    {loM : LinearOrder M} {loN : LinearOrder N} {loP : LinearOrder P}
    {a : M} {b : N} {c : P} (H₁ : OrderedEnvEquiv L r loM loN a b)
    (H₂ : OrderedEnvEquiv L r loN loP b c) :
    OrderedEnvEquiv L r loM loP a c :=
  let ⟨_, Hh₁⟩ := H₁; let ⟨_, Hh₂⟩ := H₂; ⟨_, Hh₁.trans Hh₂⟩

theorem isRelConstLanguage_iff (L : Language.{u, v}) :
    IsRelConstLanguage L ↔ ∀ n : ℕ, IsEmpty (L.Functions (n + 1)) := by rfl

theorem hasDegreeLe_iff {L : Language.{u, v}} {d : ℕ} {A : FinStruct.{u, v, w} L} :
    HasDegreeLe d A ↔ ∀ a : A.carrier, ((gaifmanGraph L A.carrier).neighborSet a).ncard ≤ d := by
  rfl

theorem hasBoundedDegree_iff {L : Language.{u, v}} {C : Set (FinStruct.{u, v, w} L)} :
    HasBoundedDegree C ↔ ∃ d : ℕ, ∀ A ∈ C, HasDegreeLe d A := by rfl

theorem isOrderInvariantOn_iff {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M] {C : Set (FinStruct.{u, v, w} L)}
    {φ : ConstGenFormula Q (withOrder L) 2} :
    IsOrderInvariantOn C φ ↔ φ.IsSentence ∧ ∀ A ∈ C, ∀ (lo₀ lo₁ : LinearOrder A.carrier),
      (let _ := orderedStructure (L := L) lo₀; φ.SentenceRealize (M := A.carrier)) ↔
        (let _ := orderedStructure (L := L) lo₁; φ.SentenceRealize (M := A.carrier)) := by rfl

theorem isOrderInvariant_iff {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M] {φ : ConstGenFormula Q (withOrder L) 2} :
    IsOrderInvariant.{u, v, w} φ ↔
      IsOrderInvariantOn (Set.univ : Set (FinStruct.{u, v, w} L)) φ := by
  rfl

theorem orderInvRealize_iff {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M] {A : FinStruct.{u, v, w} L}
    {φ : ConstGenFormula Q (withOrder L) 2} :
    OrderInvRealize A φ ↔ ∀ lo : LinearOrder A.carrier,
      (let _ := orderedStructure (L := L) lo; φ.SentenceRealize (M := A.carrier)) := by rfl

theorem orderedEnvEquiv_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} {loM : LinearOrder M} {loN : LinearOrder N}
    {a : M} {b : N} :
    OrderedEnvEquiv L r loM loN a b ↔ ∃ h : M → N, IsOrderedEnvIso L r loM loN a b h := by rfl

theorem finStruct_withLinearOrder_carrier {L : Language.{u, v}} (A : FinStruct.{u, v, w} L)
    (lo : LinearOrder A.carrier) : (A.withLinearOrder lo).carrier = A.carrier := by rfl

end Papers.arxiv_2207_04986
