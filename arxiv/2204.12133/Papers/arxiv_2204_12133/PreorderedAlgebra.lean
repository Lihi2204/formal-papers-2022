module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.ManySorted.Algebra.Basic
public import Mathlib.Order.Defs.PartialOrder

/-!
# Many-Sorted Preordered Signatures, Sentences, Algebras, Morphisms, and Satisfaction

Formalization of Section 3.1 of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as
Adjunction* (`arXiv:2204.12133v1`), under standard Lean axioms: two-sort-kind `POA` signatures
`(D, S, F)` partitioning sorts into data sorts `D` and system sorts `S` (`POASignature`,
`POASignature.ofDisjoint`), atomic equations and atomic transitions (`POAAtom`, `TransAtom`),
extraction of equation and transition premise sets (`POAAtom.eqSet`, `POAAtom.transSet`), Horn
sentences and conditional transitions (`HornSentence`, `CondTrans`), first-order `POA` sentences
(`POASentence`), preordered `(D, S, F)`-algebras (`POAlgebra`) with monotone system-sort
operations, `POA` homomorphisms (`POAHom`), isomorphisms (`POAIso`, `poaIso_iff_bijective`),
initiality (`POAlgebra.IsInitialFor`, `poaIso_of_isInitialFor`), and Tarski satisfaction
(`POASentence.Realize`, `HornSentence.HoldsIn`, `CondTrans.HoldsIn`).

## Main declarations

- `Papers.arxiv_2204_12133.POASignature`, `Papers.arxiv_2204_12133.POASignature.toMS`,
  `Papers.arxiv_2204_12133.POASignature.addConstants`,
  `Papers.arxiv_2204_12133.POASignature.ofDisjoint`
- `Papers.arxiv_2204_12133.TransAtom`, `Papers.arxiv_2204_12133.POAAtom`,
  `Papers.arxiv_2204_12133.POAAtom.eqSet`, `Papers.arxiv_2204_12133.POAAtom.transSet`,
  `Papers.arxiv_2204_12133.HornSentence`, `Papers.arxiv_2204_12133.CondTrans`,
  `Papers.arxiv_2204_12133.POASentence`
- `Papers.arxiv_2204_12133.POAlgebra`, `Papers.arxiv_2204_12133.POAHom`,
  `Papers.arxiv_2204_12133.instCategoryPOAlgebra`, `Papers.arxiv_2204_12133.POAIso`,
  `Papers.arxiv_2204_12133.poaIso_iff_bijective`,
  `Papers.arxiv_2204_12133.POAlgebra.IsInitialFor`,
  `Papers.arxiv_2204_12133.poaIso_of_isInitialFor`
- `Papers.arxiv_2204_12133.POASentence.Realize`,
  `Papers.arxiv_2204_12133.HornSentence.HoldsIn`,
  `Papers.arxiv_2204_12133.CondTrans.HoldsIn`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 3.1:
  - Definition (POA signatures, lines 813–819): `POASignature`, `POASignature.ofDisjoint`.
  - Definition (, lines 830–850): `TransAtom`, `POAAtom`, `HornSentence`,
    `CondTrans`, `POASentence`.
  - Notation (`H_=` and `H_→`, lines 880–890): `POAAtom.eqSet`, `POAAtom.transSet`.
  - Definition (POA models, lines 892–905): `SortPreorder`, `PointwiseRel`, `POAlgebra`.
  - Definition (POA model homomorphism, lines 907–924): `POAHom`, `POAIso`,
    `poaIso_iff_bijective`, `POAlgebra.IsInitialFor`, `poaIso_of_isInitialFor`.
  - Definition (POA satisfaction, lines 936–948): `POASentence.Realize`,
    `HornSentence.realize_toPOASentence_iff`, `CondTrans.realize_toPOASentence_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂ v₃ w

/-! ### 1. Preordered Algebraic Signatures -/

/-- A preordered algebraic (`POA`) signature `(D, S, F)` partitions sorts into data sorts
`DataSorts` and system sorts `SysSorts`, with operation symbols over `DataSorts ⊕ SysSorts`. -/
@[ext] structure POASignature : Type (u + 1) where
  /-- Data sorts (carriers carry only equality). -/
  DataSorts : Type u
  /-- System sorts (carriers carry preorders). -/
  SysSorts : Type u
  /-- Operation symbols indexed by input sort list and output sort in `DataSorts ⊕ SysSorts`. -/
  op : List (DataSorts ⊕ SysSorts) → DataSorts ⊕ SysSorts → Type u

namespace POASignature

/-- Empty `POA` signature over `PEmpty` data and system sorts. -/
protected def empty : POASignature.{u} := ⟨PEmpty, PEmpty, fun _ _ ↦ PEmpty⟩

/-- Default `Inhabited` instance on `POASignature`. -/
instance instInhabited : Inhabited POASignature.{u} := ⟨POASignature.empty⟩

/-- Underlying many-sorted algebraic signature `(D ∪ S, F)` of a `POA` signature `(D, S, F)`. -/
@[reducible] def toMS (sig : POASignature.{u}) : MSASignature.{u} where
  Sorts := sig.DataSorts ⊕ sig.SysSorts
  op := sig.op

lemma toMS_sorts (sig : POASignature.{u}) :
    sig.toMS.Sorts = (sig.DataSorts ⊕ sig.SysSorts) := rfl
lemma toMS_op (sig : POASignature.{u}) (w : List (sig.DataSorts ⊕ sig.SysSorts))
    (s : sig.DataSorts ⊕ sig.SysSorts) : sig.toMS.op w s = sig.op w s := rfl

/-- Constant symbols (`[]`-ary operations) of sort `s` in `sig`. -/
abbrev Constants (sig : POASignature.{u}) (s : sig.DataSorts ⊕ sig.SysSorts) : Type u :=
  sig.op [] s

/-- Extends `sig` by adjoining `X s` as new constant symbols of sort `s`. -/
@[reducible] def addConstants (sig : POASignature.{u})
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) : POASignature.{u} where
  DataSorts := sig.DataSorts
  SysSorts := sig.SysSorts
  op w s := (sig.toMS.addConstants X).op w s

lemma addConstants_dataSorts (sig : POASignature.{u})
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) :
    (sig.addConstants X).DataSorts = sig.DataSorts := rfl
lemma addConstants_sysSorts (sig : POASignature.{u})
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) :
    (sig.addConstants X).SysSorts = sig.SysSorts := rfl
@[simp] lemma addConstants_toMS (sig : POASignature.{u})
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) :
    (sig.addConstants X).toMS = sig.toMS.addConstants X := rfl

/-- Canonical equivalence `D ⊕ S ≃ ↥(D ∪ S)` for disjoint subsets `D, S : Set Sorts`. -/
noncomputable def disjointUnionEquiv {Sorts : Type u} (D S : Set Sorts) (hDS : Disjoint D S) :
    D ⊕ S ≃ ↥(D ∪ S : Set Sorts) where
  toFun
    | Sum.inl d => ⟨d.1, Set.mem_union_left S d.2⟩
    | Sum.inr s => ⟨s.1, Set.mem_union_right D s.2⟩
  invFun x := by
    classical
    exact if hx : x.1 ∈ D then Sum.inl ⟨x.1, hx⟩
      else Sum.inr ⟨x.1, (Set.mem_union _ _ _).mp x.2 |>.resolve_left hx⟩
  left_inv
    | Sum.inl d => by simp [d.2]
    | Sum.inr s => by
        have hs : s.1 ∉ D := fun hd ↦ Set.disjoint_left.mp hDS hd s.2
        simp [hs]
  right_inv x := by
    by_cases hx : x.1 ∈ D <;> simp [hx]

/-- Constructs a `POASignature` from disjoint sort subsets `D, S : Set Sorts` and operations
over `↥(D ∪ S)`. -/
noncomputable def ofDisjoint {Sorts : Type u} (D S : Set Sorts) (hDS : Disjoint D S)
    (op : List ↥(D ∪ S : Set Sorts) → ↥(D ∪ S : Set Sorts) → Type u) : POASignature.{u} where
  DataSorts := D
  SysSorts := S
  op w s := op (w.map (disjointUnionEquiv D S hDS)) (disjointUnionEquiv D S hDS s)

end POASignature

/-! ### 2. Atomic Sentences, Premise Extraction, Horn Sentences, and First-Order Sentences -/

/-- Closed atomic transition `lhs → rhs` of system sort `sort` over `sig`. -/
@[ext] structure TransAtom (sig : POASignature.{u}) : Type u where
  /-- System sort of both sides of the transition. -/
  sort : sig.SysSorts
  /-- Source ground term. -/
  lhs : GroundTerm sig.toMS (.inr sort)
  /-- Target ground term. -/
  rhs : GroundTerm sig.toMS (.inr sort)

/-- Atomic `POA` sentence over `sig`: either an atomic equation (`Sum.inl`) on any sort in `D ∪ S`
or an atomic transition (`Sum.inr`) on a system sort in `S`. -/
abbrev POAAtom (sig : POASignature.{u}) : Type u :=
  EqAtom sig.toMS ⊕ TransAtom sig

namespace POAAtom

/-- Set `H_=` of atomic equations occurring in a finite conjunction `H` of `POA` atoms. -/
def eqSet {sig : POASignature.{u}} (H : List (POAAtom sig)) : Set (EqAtom sig.toMS) :=
  { a | Sum.inl a ∈ H }

/-- Set `H_→` of atomic transitions occurring in a finite conjunction `H` of `POA` atoms. -/
def transSet {sig : POASignature.{u}} (H : List (POAAtom sig)) : Set (TransAtom sig) :=
  { a | Sum.inr a ∈ H }

/-- Filtered list of atomic equations occurring in `H`. -/
def eqList {sig : POASignature.{u}} (H : List (POAAtom sig)) : List (EqAtom sig.toMS) :=
  H.filterMap fun | .inl a => some a | .inr _ => none

/-- Filtered list of atomic transitions occurring in `H`. -/
def transList {sig : POASignature.{u}} (H : List (POAAtom sig)) : List (TransAtom sig) :=
  H.filterMap fun | .inl _ => none | .inr a => some a

@[simp, grind =] lemma mem_eqSet_iff {sig : POASignature.{u}} (H : List (POAAtom sig))
    (a : EqAtom sig.toMS) : a ∈ eqSet H ↔ Sum.inl a ∈ H := Iff.rfl

@[simp, grind =] lemma mem_transSet_iff {sig : POASignature.{u}} (H : List (POAAtom sig))
    (a : TransAtom sig) : a ∈ transSet H ↔ Sum.inr a ∈ H := Iff.rfl

@[simp] lemma mem_eqList_iff {sig : POASignature.{u}} (H : List (POAAtom sig))
    (a : EqAtom sig.toMS) : a ∈ eqList H ↔ a ∈ eqSet H := by
  simp only [eqList, List.mem_filterMap, mem_eqSet_iff]
  constructor
  · rintro ⟨x | y, hx, h⟩
    · cases Option.some.inj h; exact hx
    · cases h
  · intro ha; exact ⟨.inl a, ha, rfl⟩

@[simp] lemma mem_transList_iff {sig : POASignature.{u}} (H : List (POAAtom sig))
    (a : TransAtom sig) : a ∈ transList H ↔ a ∈ transSet H := by
  simp only [transList, List.mem_filterMap, mem_transSet_iff]
  constructor
  · rintro ⟨x | y, hx, h⟩
    · cases h
    · cases Option.some.inj h; exact hx
  · intro ha; exact ⟨.inr a, ha, rfl⟩

end POAAtom

/-- Horn sentence `∀ vars, H → C` over `sig`, where `H` is a finite conjunction of `POA` atoms
(equations and transitions in arbitrary order) and `C` is a single `POA` atom. -/
@[ext] structure HornSentence (sig : POASignature.{u}) : Type (u + 1) where
  /-- Universally quantified sort-indexed variable family. -/
  vars : sig.DataSorts ⊕ sig.SysSorts → Type u
  /-- Finite conjunction `H` of atomic equations and transitions over `sig.addConstants vars`. -/
  premises : List (POAAtom (sig.addConstants vars))
  /-- Conclusion atom (atomic equation or atomic transition). -/
  concl : POAAtom (sig.addConstants vars)

/-- Conditional transition `∀ vars, H → (lhs → rhs)` over `sig`, where `H` is a finite conjunction
of `POA` atoms and `lhs → rhs` is an atomic transition of system sort `sort`. -/
@[ext] structure CondTrans (sig : POASignature.{u}) : Type (u + 1) where
  /-- Universally quantified sort-indexed variable family. -/
  vars : sig.DataSorts ⊕ sig.SysSorts → Type u
  /-- Finite conjunction `H` of atomic equations and transitions over `sig.addConstants vars`. -/
  premises : List (POAAtom (sig.addConstants vars))
  /-- System sort of the conclusion transition. -/
  sort : sig.SysSorts
  /-- Left-hand side of the conclusion transition. -/
  lhs : GroundTerm (sig.addConstants vars).toMS (.inr sort)
  /-- Right-hand side of the conclusion transition. -/
  rhs : GroundTerm (sig.addConstants vars).toMS (.inr sort)

namespace CondTrans

/-- A conditional transition is unconditional when its premise list is empty. -/
def IsUnconditional {sig : POASignature.{u}} (γ : CondTrans sig) : Prop :=
  γ.premises = []

@[simp, grind =] lemma isUnconditional_iff {sig : POASignature.{u}} (γ : CondTrans sig) :
    γ.IsUnconditional ↔ γ.premises = [] := Iff.rfl

/-- Set `H_=` of equational premises occurring in `γ.premises`. -/
def eqSet {sig : POASignature.{u}} (γ : CondTrans sig) :
    Set (EqAtom (sig.addConstants γ.vars).toMS) :=
  POAAtom.eqSet γ.premises

/-- Set `H_→` of transition premises occurring in `γ.premises`. -/
def transSet {sig : POASignature.{u}} (γ : CondTrans sig) :
    Set (TransAtom (sig.addConstants γ.vars)) :=
  POAAtom.transSet γ.premises

/-- Embeds a conditional transition `γ` as a `HornSentence sig`. -/
def toHornSentence {sig : POASignature.{u}} (γ : CondTrans sig) : HornSentence sig where
  vars := γ.vars
  premises := γ.premises
  concl := Sum.inr ⟨γ.sort, γ.lhs, γ.rhs⟩

end CondTrans

/-- Embeds a conditional equation over `sig.toMS` as a `HornSentence sig`. -/
def condEqToHornSentence {sig : POASignature.{u}} (c : CondEq sig.toMS) : HornSentence sig where
  vars := c.vars
  premises := c.premises.map Sum.inl
  concl := Sum.inl ⟨c.sort, c.lhs, c.rhs⟩

/-- First-order sentences over a `POA` signature `sig`, extending `MSSentence` with atomic
transitions `t → t'` on system sorts. -/
inductive POASentence : POASignature.{u} → Type (u + 1) where
  /-- Truth constant `⊤`. -/
  | top {sig : POASignature.{u}} : POASentence sig
  /-- Falsity constant `⊥`. -/
  | bot {sig : POASignature.{u}} : POASentence sig
  /-- Atomic equation `lhs = rhs`. -/
  | eq {sig : POASignature.{u}} : EqAtom sig.toMS → POASentence sig
  /-- Atomic transition `lhs → rhs` on a system sort. -/
  | trans {sig : POASignature.{u}} : TransAtom sig → POASentence sig
  /-- Conjunction `ρ₁ ∧ ρ₂`. -/
  | conj {sig : POASignature.{u}} : POASentence sig → POASentence sig → POASentence sig
  /-- Disjunction `ρ₁ ∨ ρ₂`. -/
  | disj {sig : POASignature.{u}} : POASentence sig → POASentence sig → POASentence sig
  /-- Implication `ρ₁ → ρ₂`. -/
  | imp {sig : POASignature.{u}} : POASentence sig → POASentence sig → POASentence sig
  /-- Negation `¬ ρ`. -/
  | neg {sig : POASignature.{u}} : POASentence sig → POASentence sig
  /-- Universal block quantification `∀ X, ρ`. -/
  | all {sig : POASignature.{u}} (X : sig.DataSorts ⊕ sig.SysSorts → Type u) :
      POASentence (sig.addConstants X) → POASentence sig
  /-- Existential block quantification `∃ X, ρ`. -/
  | ex {sig : POASignature.{u}} (X : sig.DataSorts ⊕ sig.SysSorts → Type u) :
      POASentence (sig.addConstants X) → POASentence sig

/-- embeds a single `POAAtom sig` as a `POASentence sig`. -/
def POAAtom.toSentence {sig : POASignature.{u}} : POAAtom sig → POASentence sig
  | .inl a => .eq a
  | .inr a => .trans a

@[simp] lemma POAAtom.toSentence_inl {sig : POASignature.{u}} (a : EqAtom sig.toMS) :
    POAAtom.toSentence (.inl a : POAAtom sig) = .eq a := rfl
@[simp] lemma POAAtom.toSentence_inr {sig : POASignature.{u}} (a : TransAtom sig) :
    POAAtom.toSentence (.inr a : POAAtom sig) = .trans a := rfl

/-- Translates a `HornSentence sig` into a universally quantified `POASentence sig`. -/
def HornSentence.toPOASentence {sig : POASignature.{u}} (h : HornSentence sig) : POASentence sig :=
  .all h.vars (h.premises.foldr (fun a acc ↦ .imp (POAAtom.toSentence a) acc)
    (POAAtom.toSentence h.concl))

lemma HornSentence.toPOASentence_def {sig : POASignature.{u}} (h : HornSentence sig) :
    h.toPOASentence =
      .all h.vars (h.premises.foldr (fun a acc ↦ .imp (POAAtom.toSentence a) acc)
        (POAAtom.toSentence h.concl)) := rfl

/-- Translates a conditional transition into a universally quantified `POASentence sig`. -/
def CondTrans.toPOASentence {sig : POASignature.{u}} (γ : CondTrans sig) : POASentence sig :=
  γ.toHornSentence.toPOASentence

lemma CondTrans.toPOASentence_def {sig : POASignature.{u}} (γ : CondTrans sig) :
    γ.toPOASentence =
      .all γ.vars (γ.premises.foldr (fun a acc ↦ .imp (POAAtom.toSentence a) acc)
        (.trans ⟨γ.sort, γ.lhs, γ.rhs⟩)) := rfl

/-! ### 3. Preordered Algebras, Homomorphisms, Isomorphisms, and Initiality -/

/-- Sort-indexed binary relation equal to `Eq` on data sorts and `(le s).le` on system sorts. -/
def SortPreorder (sig : POASignature.{u}) (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s))) :
    ∀ u : sig.DataSorts ⊕ sig.SysSorts, carrier u → carrier u → Prop
  | .inl _, x, y => x = y
  | .inr s, x, y => (le s).le x y

@[simp] lemma sortPreorder_inl (sig : POASignature.{u})
    (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s))) (d : sig.DataSorts)
    (x y : carrier (.inl d)) : SortPreorder sig carrier le (.inl d) x y ↔ x = y := Iff.rfl

@[simp] lemma sortPreorder_inr (sig : POASignature.{u})
    (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s))) (s : sig.SysSorts)
    (x y : carrier (.inr s)) : SortPreorder sig carrier le (.inr s) x y ↔ (le s).le x y := Iff.rfl

lemma sortPreorder_refl (sig : POASignature.{u})
    (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s)))
    (u : sig.DataSorts ⊕ sig.SysSorts) (x : carrier u) :
    SortPreorder sig carrier le u x x := by
  cases u with
  | inl _ => rfl
  | inr s => exact (le s).le_refl x

lemma sortPreorder_trans (sig : POASignature.{u})
    (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s)))
    (u : sig.DataSorts ⊕ sig.SysSorts) {x y z : carrier u}
    (hxy : SortPreorder sig carrier le u x y) (hyz : SortPreorder sig carrier le u y z) :
    SortPreorder sig carrier le u x z := by
  cases u with
  | inl _ => exact hxy.trans hyz
  | inr s => exact (le s).le_trans x y z hxy hyz

/-- Pointwise extension of `SortPreorder sig carrier le` to argument lists `ArgList carrier w`. -/
abbrev PointwiseRel (sig : POASignature.{u}) (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s)))
    {w : List (sig.DataSorts ⊕ sig.SysSorts)} (xs ys : ArgList carrier w) : Prop :=
  ArgList.All₂ (SortPreorder sig carrier le) xs ys

/-- A `(D, S, F)`-preordered algebra consists of an underlying many-sorted `(D ∪ S, F)`-algebra
`toMS` and a `Preorder` on each system-sort carrier `toMS.carrier (.inr s)` such that all
operations with system output sort preserve `Eq` on data arguments and `≤` on system arguments. -/
@[ext] structure POAlgebra (sig : POASignature.{u}) : Type (max u (v + 1)) where
  /-- Underlying many-sorted algebra over `sig.toMS`. -/
  toMS : MSAlgebra.{u, v} sig.toMS
  /-- Preorder on each system-sort carrier. -/
  le : ∀ s : sig.SysSorts, Preorder (toMS.carrier (.inr s))
  /-- Monotonicity of every operation of system output sort. -/
  monotone' : ∀ {w : List (sig.DataSorts ⊕ sig.SysSorts)} {s : sig.SysSorts}
    (f : sig.op w (.inr s)) (xs ys : ArgList toMS.carrier w),
    PointwiseRel sig toMS.carrier le xs ys → (le s).le (toMS.op f xs) (toMS.op f ys)

namespace POAlgebra

/-- Terminal one-element `POA` algebra over `sig` in universe `v`. -/
def punit (sig : POASignature.{u}) : POAlgebra.{u, v} sig where
  toMS := MSAlgebra.punit sig.toMS
  le _ :=
    { le := fun _ _ ↦ True
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ _ _ _ ↦ trivial
      lt_iff_le_not_ge := fun _ _ ↦ by simp }
  monotone' _ _ _ _ := trivial

/-- Default `Inhabited` instance on `POAlgebra sig`. -/
instance instInhabited (sig : POASignature.{u}) : Inhabited (POAlgebra.{u, v} sig) :=
  ⟨POAlgebra.punit sig⟩

/-- Monotonicity of an operation `f : sig.op w (.inr s)` in a preordered algebra `A`. -/
theorem monotone {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    {w : List (sig.DataSorts ⊕ sig.SysSorts)} {s : sig.SysSorts} (f : sig.op w (.inr s))
    {xs ys : ArgList A.toMS.carrier w} (h : PointwiseRel sig A.toMS.carrier A.le xs ys) :
    (A.le s).le (A.toMS.op f xs) (A.toMS.op f ys) :=
  A.monotone' f xs ys h

private lemma pointwiseRel_addConstants {sig : POASignature.{u}}
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u)
    (carrier : sig.DataSorts ⊕ sig.SysSorts → Type v)
    (le : ∀ s : sig.SysSorts, Preorder (carrier (.inr s))) :
    ∀ {w : List (sig.DataSorts ⊕ sig.SysSorts)} (xs ys : ArgList carrier w),
      PointwiseRel (sig.addConstants X) carrier le xs ys → PointwiseRel sig carrier le xs ys
  | [], .nil, .nil, _ => .nil
  | u :: _, .cons x xs, .cons y ys, .cons hxy hrest =>
      .cons (by cases u <;> exact hxy) (pointwiseRel_addConstants X carrier le xs ys hrest)

/-- Expands a preordered algebra `A` to `sig.addConstants X` via valuation `θ`, keeping all
system-sort preorders unchanged. -/
def expandConstants {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    {X : sig.DataSorts ⊕ sig.SysSorts → Type u} (θ : ∀ u, X u → A.toMS.carrier u) :
    POAlgebra.{u, v} (sig.addConstants X) where
  toMS := A.toMS.expandConstants θ
  le := A.le
  monotone' {w s} f xs ys h := by
    have h' : PointwiseRel sig A.toMS.carrier A.le xs ys :=
      pointwiseRel_addConstants X A.toMS.carrier A.le xs ys h
    cases w with
    | nil =>
        rcases f with f | _
        · exact A.monotone f (xs := xs) (ys := ys) h'
        · exact (A.le s).le_refl _
    | cons _ _ => exact A.monotone f (xs := xs) (ys := ys) h'

@[simp] lemma expandConstants_toMS {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    {X : sig.DataSorts ⊕ sig.SysSorts → Type u} (θ : ∀ u, X u → A.toMS.carrier u) :
    (A.expandConstants θ).toMS = A.toMS.expandConstants θ := rfl
@[simp] lemma expandConstants_le {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    {X : sig.DataSorts ⊕ sig.SysSorts → Type u} (θ : ∀ u, X u → A.toMS.carrier u) :
    (A.expandConstants θ).le = A.le := rfl

/-- Two `Preorder` structures on the same type with equivalent relations are equal. -/
lemma preorder_ext {α : Type v} {p₁ p₂ : Preorder α}
    (h : ∀ x y : α, p₁.le x y ↔ p₂.le x y) : p₁ = p₂ := by
  have hle : p₁.toLE = p₂.toLE :=
    congrArg LE.mk (funext fun x ↦ funext fun y ↦ propext (h x y))
  have hlt : p₁.toLT = p₂.toLT :=
    congrArg LT.mk (funext fun x ↦ funext fun y ↦
      propext ((p₁.lt_iff_le_not_ge x y).trans
        ((and_congr (h x y) (not_congr (h y x))).trans (p₂.lt_iff_le_not_ge x y).symm)))
  cases p₁; cases p₂; dsimp at hle hlt; subst hle; subst hlt; rfl

/-- Extensionality for `POAlgebra` modulo equality of underlying `MSAlgebra`s and system-sort
preorders. -/
lemma ext' {sig : POASignature.{u}} {A B : POAlgebra.{u, v} sig} (hMS : A.toMS = B.toMS)
    (hle : ∀ s (x y : A.toMS.carrier (.inr s)),
      (A.le s).le x y ↔
        (B.le s).le (cast (congrArg (fun M ↦ M.carrier (.inr s)) hMS) x)
          (cast (congrArg (fun M ↦ M.carrier (.inr s)) hMS) y)) : A = B := by
  cases A with | mk mA lA pA =>
  cases B with | mk mB lB pB =>
  dsimp at hMS; subst hMS; congr 1
  funext s; exact preorder_ext (hle s)

end POAlgebra

/-- Homomorphism between `POA` algebras `A` and `B`: an `MSA` homomorphism `toMS` that is
monotone on every system sort. -/
@[ext] structure POAHom {sig : POASignature.{u}} (A : POAlgebra.{u, v₁} sig)
    (B : POAlgebra.{u, v₂} sig) : Type (max u v₁ v₂) where
  /-- Underlying many-sorted algebra homomorphism. -/
  toMS : MSHom A.toMS B.toMS
  /-- Monotonicity on every system sort. -/
  monotone' : ∀ (s : sig.SysSorts) {x y : A.toMS.carrier (.inr s)},
    (A.le s).le x y → (B.le s).le (toMS (.inr s) x) (toMS (.inr s) y)

namespace POAHom

/-- Coercion from a `POAHom A B` to its underlying sort-indexed function family. -/
instance instCoeFun {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} :
    CoeFun (POAHom A B) (fun _ ↦ ∀ u, A.toMS.carrier u → B.toMS.carrier u) :=
  ⟨fun h ↦ h.toMS⟩

/-- Monotonicity of a `POA` homomorphism `h` on system sort `s`. -/
theorem monotone {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (h : POAHom A B) (s : sig.SysSorts)
    {x y : A.toMS.carrier (.inr s)} (hxy : (A.le s).le x y) :
    (B.le s).le (h (.inr s) x) (h (.inr s) y) :=
  h.monotone' s hxy

/-- Identity `POA` homomorphism on `A`. -/
protected def id {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) : POAHom A A where
  toMS := MSHom.id A.toMS
  monotone' _ _ _ h := h

@[simp] lemma id_toMS {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) :
    (POAHom.id A).toMS = MSHom.id A.toMS := rfl
@[simp] lemma id_apply {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (u : sig.DataSorts ⊕ sig.SysSorts) (x : A.toMS.carrier u) : POAHom.id A u x = x := rfl

/-- Composition of `POA` homomorphisms `g ∘ f`. -/
def comp {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig} {B : POAlgebra.{u, v₂} sig}
    {C : POAlgebra.{u, v₃} sig} (g : POAHom B C) (f : POAHom A B) : POAHom A C where
  toMS := g.toMS.comp f.toMS
  monotone' s _ _ h := g.monotone s (f.monotone s h)

@[simp] lemma comp_toMS {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} {C : POAlgebra.{u, v₃} sig} (g : POAHom B C) (f : POAHom A B) :
    (g.comp f).toMS = g.toMS.comp f.toMS := rfl
@[simp] lemma comp_apply {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} {C : POAlgebra.{u, v₃} sig} (g : POAHom B C) (f : POAHom A B)
    (u : sig.DataSorts ⊕ sig.SysSorts) (x : A.toMS.carrier u) :
    g.comp f u x = g u (f u x) := rfl
@[simp] lemma id_comp {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (f : POAHom A B) : (POAHom.id B).comp f = f := rfl
@[simp] lemma comp_id {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (f : POAHom A B) : f.comp (POAHom.id A) = f := rfl
@[simp] lemma comp_assoc {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} {C : POAlgebra.{u, v₃} sig} {D : POAlgebra.{u, w} sig}
    (h : POAHom C D) (g : POAHom B C) (f : POAHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end POAHom

/-- Category structure on `POAlgebra.{u, v} sig`. -/
instance instCategoryPOAlgebra (sig : POASignature.{u}) :
    CategoryTheory.Category.{max u v, max u (v + 1)} (POAlgebra.{u, v} sig) where
  Hom A B := POAHom A B; id A := POAHom.id A; comp f g := POAHom.comp g f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

@[simp] lemma poa_cat_id_eq {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) :
    (CategoryTheory.CategoryStruct.id A : POAHom A A) = POAHom.id A := rfl
@[simp] lemma poa_cat_comp_eq {sig : POASignature.{u}} {A B C : POAlgebra.{u, v} sig}
    (f : A ⟶ B) (g : B ⟶ C) :
    (CategoryTheory.CategoryStruct.comp f g : POAHom A C) = g.comp f := rfl

/-- Isomorphism between `POA` algebras `A` and `B`. -/
@[ext] structure POAIso {sig : POASignature.{u}} (A : POAlgebra.{u, v₁} sig)
    (B : POAlgebra.{u, v₂} sig) : Type (max u v₁ v₂) where
  /-- Forward `POA` homomorphism. -/
  hom : POAHom A B
  /-- Inverse `POA` homomorphism. -/
  inv : POAHom B A
  /-- Left inverse law `inv ∘ hom = id`. -/
  hom_inv_id : inv.comp hom = POAHom.id A
  /-- Right inverse law `hom ∘ inv = id`. -/
  inv_hom_id : hom.comp inv = POAHom.id B

namespace POAIso

/-- Underlying many-sorted algebra isomorphism `A.toMS ≅ B.toMS`. -/
def toMS {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig} {B : POAlgebra.{u, v₂} sig}
    (e : POAIso A B) : MSIso A.toMS B.toMS where
  hom := e.hom.toMS
  inv := e.inv.toMS
  hom_inv_id := congrArg POAHom.toMS e.hom_inv_id
  inv_hom_id := congrArg POAHom.toMS e.inv_hom_id

/-- Reflexive `POA` isomorphism on `A`. -/
protected def refl {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) : POAIso A A :=
  ⟨POAHom.id A, POAHom.id A, rfl, rfl⟩
/-- Symmetry of `POA` isomorphisms. -/
protected def symm {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (e : POAIso A B) : POAIso B A :=
  ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩
/-- Transitivity of `POA` isomorphisms. -/
protected def trans {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} {C : POAlgebra.{u, v₃} sig}
    (e₁ : POAIso A B) (e₂ : POAIso B C) : POAIso A C where
  hom := e₂.hom.comp e₁.hom; inv := e₁.inv.comp e₂.inv
  hom_inv_id := by
    rw [POAHom.comp_assoc, ← POAHom.comp_assoc e₂.inv, e₂.hom_inv_id, POAHom.id_comp,
      e₁.hom_inv_id]
  inv_hom_id := by
    rw [POAHom.comp_assoc, ← POAHom.comp_assoc e₁.hom, e₁.inv_hom_id, POAHom.id_comp,
      e₂.inv_hom_id]

@[simp] lemma hom_inv_apply {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (e : POAIso A B) (u : sig.DataSorts ⊕ sig.SysSorts)
    (x : A.toMS.carrier u) : e.inv u (e.hom u x) = x :=
  e.toMS.hom_inv_apply u x
@[simp] lemma inv_hom_apply {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (e : POAIso A B) (u : sig.DataSorts ⊕ sig.SysSorts)
    (y : B.toMS.carrier u) : e.hom u (e.inv u y) = y :=
  e.toMS.inv_hom_apply u y

lemma bijective {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (e : POAIso A B) (u : sig.DataSorts ⊕ sig.SysSorts) :
    Function.Bijective (e.hom u) :=
  e.toMS.bijective u

lemma orderReflecting {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (e : POAIso A B) (s : sig.SysSorts)
    {x y : A.toMS.carrier (.inr s)}
    (hxy : (B.le s).le (e.hom (.inr s) x) (e.hom (.inr s) y)) : (A.le s).le x y := by
  have h1 := e.inv.monotone s hxy
  rwa [e.hom_inv_apply (.inr s) x, e.hom_inv_apply (.inr s) y] at h1

end POAIso

/-- Constructs a `POAIso A B` from a `POA` homomorphism `h` that is sortwise bijective and
reflects preorders on every system sort. -/
noncomputable def poaIsoOfBijective {sig : POASignature.{u}} {A : POAlgebra.{u, v₁} sig}
    {B : POAlgebra.{u, v₂} sig} (h : POAHom A B)
    (hb : ∀ u, Function.Bijective (h u))
    (hrefl : ∀ s {x y : A.toMS.carrier (.inr s)},
      (B.le s).le (h (.inr s) x) (h (.inr s) y) → (A.le s).le x y) :
    POAIso A B :=
  let msIso := msIsoOfBijective h.toMS hb
  { hom := h
    inv :=
      { toMS := msIso.inv
        monotone' := fun s x y hxy ↦ by
          refine hrefl s ?_
          have hx : h (.inr s) (msIso.inv (.inr s) x) = x := msIso.inv_hom_apply (.inr s) x
          have hy : h (.inr s) (msIso.inv (.inr s) y) = y := msIso.inv_hom_apply (.inr s) y
          rwa [hx, hy] }
    hom_inv_id := POAHom.ext msIso.hom_inv_id
    inv_hom_id := POAHom.ext msIso.inv_hom_id }

/-- Two `POA` algebras are isomorphic iff there exists a `POA` homomorphism that is sortwise
bijective and reflects preorders on every system sort. -/
theorem poaIso_iff_bijective {sig : POASignature.{u}} (A : POAlgebra.{u, v₁} sig)
    (B : POAlgebra.{u, v₂} sig) :
    Nonempty (POAIso A B) ↔
      ∃ h : POAHom A B, (∀ u, Function.Bijective (h u)) ∧
        (∀ s {x y : A.toMS.carrier (.inr s)},
          (B.le s).le (h (.inr s) x) (h (.inr s) y) → (A.le s).le x y) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom, e.bijective, e.orderReflecting⟩,
   fun ⟨h, hb, hrefl⟩ ↦ ⟨poaIsoOfBijective h hb hrefl⟩⟩

/-- Equivalence between `POAIso A B` and categorical isomorphisms `A ≅ B` in `POAlgebra sig`. -/
def poaIsoEquivCatIso {sig : POASignature.{u}} (A B : POAlgebra.{u, v} sig) :
    POAIso A B ≃ (A ≅ B) where
  toFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  invFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  left_inv _ := rfl; right_inv _ := rfl

/-- Initiality of a `POA` algebra `A` in a class `C : POAlgebra.{u, v} sig → Prop`. -/
def POAlgebra.IsInitialFor {sig : POASignature.{u}} (C : POAlgebra.{u, v} sig → Prop)
    (A : POAlgebra.{u, v} sig) : Prop :=
  C A ∧ ∀ (B : POAlgebra.{u, v} sig), C B → Nonempty (Unique (POAHom A B))

@[simp, grind =] lemma POAlgebra.isInitialFor_iff {sig : POASignature.{u}}
    (C : POAlgebra.{u, v} sig → Prop) (A : POAlgebra.{u, v} sig) :
    A.IsInitialFor C ↔
      C A ∧ ∀ (B : POAlgebra.{u, v} sig), C B → Nonempty (Unique (POAHom A B)) := Iff.rfl

/-- Any two `POA` algebras initial for the same class `C` are isomorphic. -/
theorem poaIso_of_isInitialFor {sig : POASignature.{u}} {C : POAlgebra.{u, v} sig → Prop}
    {A B : POAlgebra.{u, v} sig} (hA : A.IsInitialFor C) (hB : B.IsInitialFor C) :
    Nonempty (POAIso A B) := by
  obtain ⟨uAB⟩ := hA.2 B hB.1; obtain ⟨uBA⟩ := hB.2 A hA.1
  obtain ⟨uAA⟩ := hA.2 A hA.1; obtain ⟨uBB⟩ := hB.2 B hB.1
  exact ⟨{ hom := uAB.default
           inv := uBA.default
           hom_inv_id := (uAA.uniq (uBA.default.comp uAB.default)).trans
             (uAA.uniq (POAHom.id A)).symm
           inv_hom_id := (uBB.uniq (uAB.default.comp uBA.default)).trans
             (uBB.uniq (POAHom.id B)).symm }⟩

end Papers.arxiv_2204_12133
