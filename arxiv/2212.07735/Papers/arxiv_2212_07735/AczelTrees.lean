module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v1),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Data.W.Bisim
public import Papers.arxiv_2212_07735.Games

/-!
# Aczel Type Trees, Path Pruning, and Inhabited-Node Equivalence

This module formalizes Section 5 (`\label{sec:discussion}`) of Martín Escardó and Paulo Oliva,
*"Higher-order Games with Dependent Types"* (`arXiv:2212.07735v1`), comparing dependent type
trees `TypeTree` against Aczel's iterative-set `W`-type `AczelTree := WType (id : Type u → Type u)`
and developing constructive path-preserving pruning.

## Main declarations

- `AczelTree`, `aczelTreeEquivPSet`, `aczelTreeQuotientBisimEquivZFSet`: Aczel's well-founded tree
  type `WType (id : Type u → Type u)` and its equivalences with `PSet` and `ZFSet`.
- `TypeTree.AllInternalInhabited`, `TypeTree.allInternalInhabited_of_strategy`,
  `nonempty_strategy_iff_allInternalInhabited`: strategy existence vs inhabited internal nodes.
- `TypeTree.Iso`, `TypeTree.isoSetoid`, `TypeTree.toAczel`, `AczelTree.IsDecidable`,
  `AczelTree.DecidableSubtypeTree`, `AczelTree.decidableSubtypeIsoSetoid`, `AczelTree.ofAczel`,
  `inhabitedIsoQuotientEquivDecidableAczel`, `inhabitedIsoQuotientEquivDecidableSubtypeAczel`,
  `inhabitedTypeTreeEquivCanonicalAczel`: tree isomorphisms and bijections between
  inhabited-node `TypeTree`s and decidable-node `AczelTree`s.
- `AczelPath`, `AczelPath.mapPath`, `AczelPath.pathEquiv`, `pathEquivAczelPathToAczel`,
  `pathEquivAczelPathToAczel_mapPath`, `aczelPathEquivPathOfAczel`,
  `aczelPathEquivPathOfAczel_mapPath`, `aczelPathEquivPathOfAczel_pathEquivAczelPathToAczel`,
  `pathEquivAczelPathToAczel_aczelPathEquivPathOfAczel`: Aczel paths, `WType.Iso` functoriality,
  naturality, and round-trip path coherence along `toAczel` and `ofAczel`.
- `TypeTree.prune`, `TypeTree.pathPruneEquiv`, `TypeTree.prunePruneIso`,
  `TypeTree.prunePruneIso_pathEquiv_pathPruneEquiv`,
  `TypeTree.allInternalInhabited_prune_iff_nonempty_path`: constructive path-preserving pruning
  without decidable nodes, idempotence path coherence, plus two-level and dead-branch witnesses.

## Source correspondence

- `DTT.tex`, Section 5 (`\label{sec:discussion}`):
  - `Tree_A` and ZFC equivalences: `AczelTree`, `aczelTreeEquivPSet`,
    `aczelTreeQuotientBisimEquivZFSet`
  - Strategy vs internal node inhabitation: `TypeTree.allInternalInhabited_of_strategy`,
    `nonempty_strategy_iff_allInternalInhabited`
  - Inhabited-node `Tree` vs decidable-node `Tree_A`: `TypeTree.toAczel`, `AczelTree.IsDecidable`,
    `AczelTree.isDecidable_iff_nonempty_allNodesDecidable`, `AczelTree.DecidableSubtypeTree`,
    `AczelTree.ofAczel`, `inhabitedIsoQuotientEquivDecidableAczel`,
    `inhabitedIsoQuotientEquivDecidableSubtypeAczel`, `inhabitedTypeTreeEquivCanonicalAczel`
  - Aczel paths, naturality, and round-trip coherence: `AczelPath`, `AczelPath.mapPath`,
    `AczelPath.pathEquiv`, `TypeTree.HasNoEmptyLeaves`, `AczelTree.isEmpty_path_toRawTypeTree`,
    `pathEquivAczelPathToAczel`, `pathEquivAczelPathToAczel_mapPath`, `aczelPathEquivPathOfAczel`,
    `aczelPathEquivPathOfAczel_mapPath`, `aczelPathEquivPathOfAczel_pathEquivAczelPathToAczel`,
    `pathEquivAczelPathToAczel_aczelPathEquivPathOfAczel`,
    `pathEquivAczelPathToAczel_twoLevelPathTrue`
  - Constructive `prune`: `TypeTree.prune`, `TypeTree.pathPruneEquiv`, `TypeTree.prunePruneIso`,
    `TypeTree.prunePruneIso_pathEquiv_pathPruneEquiv`,
    `TypeTree.allInternalInhabited_prune_of_nonempty_path`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

universe u

/-- Aczel's type `Tree_A` (`arXiv:2212.07735v1`, Section 5): Martin-Löf well-founded trees
`WType (id : Type u → Type u)`, whose leaves are nodes `⟨X, f⟩` with empty `X`. -/
abbrev AczelTree : Type (u + 1) :=
  WType (id : Type u → Type u)

/-- Canonical equivalence identifying `AczelTree.{u}` with ZFC pre-sets `PSet.{u}` via
`WType.equivPSet`. -/
def aczelTreeEquivPSet : AczelTree.{u} ≃ PSet.{u} :=
  WType.equivPSet

/-- Evaluation of `aczelTreeEquivPSet` on a `WType.mk` node. -/
@[simp]
theorem aczelTreeEquivPSet_mk (X : Type u) (f : X → AczelTree.{u}) :
    aczelTreeEquivPSet (WType.mk X f) = PSet.mk X (fun x ↦ aczelTreeEquivPSet (f x)) :=
  WType.equivPSet_mk X f

/-- Evaluation of `aczelTreeEquivPSet.symm` on a `PSet.mk` pre-set. -/
@[simp]
theorem aczelTreeEquivPSet_symm_mk (X : Type u) (A : X → PSet.{u}) :
    aczelTreeEquivPSet.symm (PSet.mk X A) = WType.mk X (fun x ↦ aczelTreeEquivPSet.symm (A x)) :=
  WType.equivPSet_symm_mk X A

/-- Canonical equivalence identifying the bisimulation quotient of `AczelTree.{u}` with ZFC
sets `ZFSet.{u}` via `WType.quotientBisimEquivZFSet`. -/
def aczelTreeQuotientBisimEquivZFSet :
    Quotient (WType.bisimSetoid (id : Type u → Type u)) ≃ ZFSet.{u} :=
  WType.quotientBisimEquivZFSet

/-- Evaluation of `aczelTreeQuotientBisimEquivZFSet` on a bisimulation equivalence class. -/
@[simp]
theorem aczelTreeQuotientBisimEquivZFSet_mk (a : AczelTree.{u}) :
    aczelTreeQuotientBisimEquivZFSet
        (Quotient.mk (WType.bisimSetoid (id : Type u → Type u)) a) =
      ZFSet.mk (aczelTreeEquivPSet a) :=
  rfl

/-- Evaluation of `aczelTreeQuotientBisimEquivZFSet.symm` on a ZFC set `ZFSet.mk p`. -/
@[simp]
theorem aczelTreeQuotientBisimEquivZFSet_symm_mk (p : PSet.{u}) :
    aczelTreeQuotientBisimEquivZFSet.symm (ZFSet.mk p) =
      Quotient.mk (WType.bisimSetoid (id : Type u → Type u)) (aczelTreeEquivPSet.symm p) :=
  rfl

namespace TypeTree

/-- Predicate asserting that every internal (branching) node `X` in a dependent type tree
`Xt : TypeTree.{u}` is inhabited (`Nonempty X`). -/
def AllInternalInhabited : TypeTree.{u} → Prop
  | .empty => True
  | .branch X Xf => Nonempty X ∧ ∀ x : X, AllInternalInhabited (Xf x)

/-- Unfolding characterization of `AllInternalInhabited` on the empty tree. -/
@[simp, grind =]
theorem allInternalInhabited_empty :
    (TypeTree.empty : TypeTree.{u}).AllInternalInhabited ↔ True :=
  Iff.rfl

/-- Unfolding characterization of `AllInternalInhabited` on a branching tree. -/
@[simp, grind =]
theorem allInternalInhabited_branch_iff (X : Type u) (Xf : X → TypeTree.{u}) :
    (TypeTree.branch X Xf).AllInternalInhabited ↔
      Nonempty X ∧ ∀ x : X, (Xf x).AllInternalInhabited :=
  Iff.rfl

/-- Constructive observation from Section 5: any strategy on `Xt` forces all internal nodes of
`Xt` to be inhabited. -/
theorem allInternalInhabited_of_strategy :
    ∀ {Xt : TypeTree.{u}}, Strategy Xt → Xt.AllInternalInhabited
  | .empty, _ => trivial
  | .branch _ _, (x₀, σf) => ⟨⟨x₀⟩, fun x ↦ allInternalInhabited_of_strategy (σf x)⟩

/-- Predicate expressing that `Xt` contains no `.empty` (`[]`) leaf constructor anywhere. -/
def HasNoEmptyLeaves : TypeTree.{u} → Prop
  | .empty => False
  | .branch _ Xf => ∀ x, HasNoEmptyLeaves (Xf x)

/-- Unfolding characterization of `HasNoEmptyLeaves` on the empty tree. -/
@[simp, grind =]
theorem hasNoEmptyLeaves_empty :
    (TypeTree.empty : TypeTree.{u}).HasNoEmptyLeaves ↔ False :=
  Iff.rfl

/-- Unfolding characterization of `HasNoEmptyLeaves` on a branching tree. -/
@[simp, grind =]
theorem hasNoEmptyLeaves_branch_iff (X : Type u) (Xf : X → TypeTree.{u}) :
    (TypeTree.branch X Xf).HasNoEmptyLeaves ↔ ∀ x : X, (Xf x).HasNoEmptyLeaves :=
  Iff.rfl

/-- Any dependent type tree without `[]` leaves has an empty naive `Path` type. -/
theorem isEmpty_path_of_hasNoEmptyLeaves :
    ∀ {Xt : TypeTree.{u}}, Xt.HasNoEmptyLeaves → IsEmpty (Path Xt)
  | .empty, h => False.elim h
  | .branch _ _, h => ⟨fun ⟨x, xs⟩ ↦ (isEmpty_path_of_hasNoEmptyLeaves (h x)).false xs⟩

/-- Proof-relevant tree isomorphism on `TypeTree.{u}`: `.empty` is isomorphic only to `.empty`, and
`.branch X Xf` is isomorphic to `.branch Y Yf` via an equivalence `X ≃ Y` and fiberwise child
isomorphisms. -/
def Iso : TypeTree.{u} → TypeTree.{u} → Type u
  | .empty, .empty => PUnit.{u + 1}
  | .branch X Xf, .branch Y Yf => Σ e : X ≃ Y, ∀ x : X, Iso (Xf x) (Yf (e x))
  | _, _ => PEmpty.{u + 1}

namespace Iso

/-- Identity isomorphism on `Xt : TypeTree.{u}`. -/
def refl : ∀ Xt : TypeTree.{u}, Iso Xt Xt
  | .empty => PUnit.unit
  | .branch X Xf => ⟨Equiv.refl X, fun x ↦ refl (Xf x)⟩

/-- Inverse isomorphism on `TypeTree.{u}`. -/
def symm : ∀ {t₁ t₂ : TypeTree.{u}}, Iso t₁ t₂ → Iso t₂ t₁
  | .empty, .empty, _ => PUnit.unit
  | .empty, .branch _ _, p => p.elim
  | .branch _ _, .empty, p => p.elim
  | .branch _ Xf, .branch _ Yf, ⟨e, h⟩ =>
    ⟨e.symm, fun y ↦
      Eq.mp (congrArg (fun z ↦ Iso (Yf z) (Xf (e.symm y))) (e.apply_symm_apply y))
        (h (e.symm y)).symm⟩

/-- Composition of isomorphisms on `TypeTree.{u}`. -/
def trans : ∀ {t₁ t₂ t₃ : TypeTree.{u}}, Iso t₁ t₂ → Iso t₂ t₃ → Iso t₁ t₃
  | .empty, .empty, .empty, _, _ => PUnit.unit
  | .empty, .branch _ _, _, p, _ => p.elim
  | .branch _ _, .empty, _, p, _ => p.elim
  | _, .empty, .branch _ _, _, q => q.elim
  | _, .branch _ _, .empty, _, q => q.elim
  | .branch _ _, .branch _ _, .branch _ _, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩ =>
    ⟨e₁.trans e₂, fun x ↦ (h₁ x).trans (h₂ (e₁ x))⟩

private theorem branch_ext {X Y : Type u} {Xf : X → TypeTree.{u}} {Yf : Y → TypeTree.{u}}
    {e₁ e₂ : X ≃ Y} (he : e₁ = e₂)
    {h₁ : ∀ x : X, Iso (Xf x) (Yf (e₁ x))} {h₂ : ∀ x : X, Iso (Xf x) (Yf (e₂ x))}
    (hh : ∀ x : X, HEq (h₁ x) (h₂ x)) :
    (⟨e₁, h₁⟩ : Iso (.branch X Xf) (.branch Y Yf)) = ⟨e₂, h₂⟩ := by
  subst he; congr; funext x; exact eq_of_heq (hh x)

private theorem symm_trans_child_heq {t₀ : TypeTree.{u}} {Y : Type u} (Yf : Y → TypeTree.{u})
    {y' y : Y} (hy : y' = y) (q : Iso t₀ (Yf y')) (hq : q.symm.trans q = refl (Yf y')) :
    HEq ((Eq.mp (congrArg (fun z ↦ Iso (Yf z) t₀) hy) q.symm).trans q) (refl (Yf y)) := by
  subst hy; exact heq_of_eq hq

/-- Left inverse law `p.symm.trans p = Iso.refl t₂` in the `TypeTree` isomorphism groupoid. -/
theorem symm_trans : ∀ {t₁ t₂ : TypeTree.{u}} (p : Iso t₁ t₂), p.symm.trans p = refl t₂
  | .empty, .empty, _ => rfl
  | .empty, .branch _ _, p => p.elim
  | .branch _ _, .empty, p => p.elim
  | .branch _ _, .branch _ Yf, ⟨e, h⟩ =>
    branch_ext (Equiv.symm_trans_self e) fun y ↦
      symm_trans_child_heq Yf (e.apply_symm_apply y) (h (e.symm y)) (symm_trans (h (e.symm y)))

/-- Right inverse law `p.trans p.symm = Iso.refl t₁` in the `TypeTree` isomorphism groupoid. -/
theorem trans_symm : ∀ {t₁ t₂ : TypeTree.{u}} (p : Iso t₁ t₂), p.trans p.symm = refl t₁
  | .empty, .empty, _ => rfl
  | .empty, .branch _ _, p => p.elim
  | .branch _ _, .empty, p => p.elim
  | .branch X Xf, .branch _ Yf, ⟨e, h⟩ => by
    refine branch_ext (Equiv.self_trans_symm e) fun x ↦ ?_
    have hx := e.symm_apply_apply x
    have hy := e.apply_symm_apply (e x)
    change HEq ((h x).trans (Eq.mp (congrArg (fun z ↦ Iso (Yf z) (Xf (e.symm (e x)))) hy)
      (h (e.symm (e x))).symm)) (refl (Xf x))
    have hRec := trans_symm (h (e.symm (e x)))
    clear trans_symm
    generalize e.symm (e x) = x' at hx hy hRec ⊢
    subst hx; rw [Subsingleton.elim hy rfl]; exact heq_of_eq hRec

/-- Push a path along a `TypeTree.Iso`. -/
def mapPath : ∀ {t₁ t₂ : TypeTree.{u}}, Iso t₁ t₂ → Path t₁ → Path t₂
  | .empty, .empty, _, _ => Path.empty
  | .empty, .branch _ _, p, _ => p.elim
  | .branch _ _, .empty, p, _ => p.elim
  | .branch _ _, .branch _ _, ⟨e, h⟩, ⟨x, xs⟩ => ⟨e x, mapPath (h x) xs⟩

/-- Identity law `mapPath (Iso.refl Xt) xs = xs` for `TypeTree.Iso.mapPath`. -/
@[simp, grind =]
theorem mapPath_refl : ∀ {Xt : TypeTree.{u}} (xs : Path Xt), mapPath (refl Xt) xs = xs
  | .empty, _ => rfl
  | .branch _ _, ⟨x, xs⟩ => congrArg (Path.cons x) (mapPath_refl xs)

/-- Functoriality of `mapPath` with respect to isomorphism composition. -/
theorem mapPath_trans :
    ∀ {t₁ t₂ t₃ : TypeTree.{u}} (p : Iso t₁ t₂) (q : Iso t₂ t₃) (xs : Path t₁),
      mapPath (p.trans q) xs = mapPath q (mapPath p xs)
  | .empty, .empty, .empty, _, _, _ => rfl
  | .empty, .branch _ _, _, p, _, _ => p.elim
  | .branch _ _, .empty, _, p, _, _ => p.elim
  | _, .empty, .branch _ _, _, q, _ => q.elim
  | _, .branch _ _, .empty, _, q, _ => q.elim
  | .branch _ _, .branch _ _, .branch _ _, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩, ⟨x, xs⟩ =>
    congrArg (Path.cons (e₂ (e₁ x))) (mapPath_trans (h₁ x) (h₂ (e₁ x)) xs)

/-- Path equivalence `Path t₁ ≃ Path t₂` induced by a tree isomorphism `Iso t₁ t₂`. -/
def pathEquiv {t₁ t₂ : TypeTree.{u}} (p : Iso t₁ t₂) : Path t₁ ≃ Path t₂ where
  toFun := mapPath p
  invFun := mapPath p.symm
  left_inv xs := by rw [← mapPath_trans p p.symm xs, trans_symm p, mapPath_refl]
  right_inv ys := by rw [← mapPath_trans p.symm p ys, symm_trans p, mapPath_refl]

end Iso

/-- Isomorphism setoid on `TypeTree.{u}`. -/
def isoSetoid : Setoid TypeTree.{u} where
  r x y := Nonempty (Iso x y)
  iseqv := ⟨fun x ↦ ⟨Iso.refl x⟩, fun ⟨p⟩ ↦ ⟨p.symm⟩, fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.trans q⟩⟩

/-- Subtype of dependent type trees whose internal nodes are all inhabited. -/
abbrev InhabitedTree : Type (u + 1) :=
  { Xt : TypeTree.{u} // Xt.AllInternalInhabited }

/-- Isomorphism setoid restricted to inhabited-internal-node type trees. -/
def inhabitedIsoSetoid : Setoid InhabitedTree.{u} :=
  Setoid.comap Subtype.val isoSetoid

/-- Convert a dependent type tree `Xt : TypeTree.{u}` to an `AczelTree.{u}` by replacing empty
leaves `[]` with `WType.mk PEmpty PEmpty.elim`. -/
def toAczel : TypeTree.{u} → AczelTree.{u}
  | .empty => WType.mk PEmpty.{u + 1} PEmpty.elim
  | .branch X Xf => WType.mk X fun x ↦ toAczel (Xf x)

/-- Evaluation of `TypeTree.toAczel` on the empty tree. -/
@[simp, grind =]
theorem toAczel_empty :
    (TypeTree.empty : TypeTree.{u}).toAczel = WType.mk PEmpty.{u + 1} PEmpty.elim :=
  rfl

/-- Evaluation of `TypeTree.toAczel` on a branching tree. -/
@[simp, grind =]
theorem toAczel_branch (X : Type u) (Xf : X → TypeTree.{u}) :
    (TypeTree.branch X Xf).toAczel = WType.mk X fun x ↦ (Xf x).toAczel :=
  rfl

/-- Push a `TypeTree.Iso` forward to an Aczel tree isomorphism `WType.Iso`. -/
def Iso.toAczelIso : ∀ {t₁ t₂ : TypeTree.{u}}, Iso t₁ t₂ → WType.Iso t₁.toAczel t₂.toAczel
  | .empty, .empty, _ => WType.Iso.mkIso (Equiv.refl PEmpty.{u + 1}) fun x ↦ x.elim
  | .empty, .branch _ _, p => p.elim
  | .branch _ _, .empty, p => p.elim
  | .branch _ _, .branch _ _, ⟨e, h⟩ => WType.Iso.mkIso e fun x ↦ toAczelIso (h x)

/-- Root arity equivalence of `Iso.toAczelIso` on branching trees. -/
@[simp]
theorem Iso.indexEquiv_toAczelIso {X Y : Type u} {Xf : X → TypeTree.{u}}
    {Yf : Y → TypeTree.{u}} (e : X ≃ Y) (h : ∀ x : X, Iso (Xf x) (Yf (e x))) :
    (Iso.toAczelIso (t₁ := .branch X Xf) (t₂ := .branch Y Yf) ⟨e, h⟩).indexEquiv = e :=
  WType.Iso.indexEquiv_mkIso
    (x := (TypeTree.branch X Xf).toAczel) (y := (TypeTree.branch Y Yf).toAczel)
    e fun x ↦ Iso.toAczelIso (h x)

/-- Heterogeneous child isomorphism of `Iso.toAczelIso` on branching trees. -/
@[simp]
theorem Iso.childIso_toAczelIso {X Y : Type u} {Xf : X → TypeTree.{u}}
    {Yf : Y → TypeTree.{u}} (e : X ≃ Y) (h : ∀ x : X, Iso (Xf x) (Yf (e x))) (x : X) :
    HEq ((Iso.toAczelIso (t₁ := .branch X Xf) (t₂ := .branch Y Yf) ⟨e, h⟩).childIso x)
      (Iso.toAczelIso (h x)) := by
  have hEq := WType.Iso.childIso_mkIso
    (x := (TypeTree.branch X Xf).toAczel) (y := (TypeTree.branch Y Yf).toAczel)
    e (fun z ↦ Iso.toAczelIso (h z)) x
  dsimp only [toAczel, WType.child_mk] at hEq
  exact heq_of_eq hEq

end TypeTree

/-- Classical characterization of strategy existence from Section 5: `Strategy Xt` is nonempty if
and only if every internal node of `Xt` is inhabited. -/
theorem nonempty_strategy_iff_allInternalInhabited :
    ∀ Xt : TypeTree.{u}, Nonempty (Strategy Xt) ↔ Xt.AllInternalInhabited
  | .empty => ⟨fun _ ↦ trivial, fun _ ↦ ⟨Structure.empty _⟩⟩
  | .branch X Xf => by
    constructor
    · rintro ⟨σ⟩
      exact TypeTree.allInternalInhabited_of_strategy σ
    · rintro ⟨⟨x₀⟩, hSub⟩
      exact ⟨Structure.cons x₀ fun x ↦
        Classical.choice ((nonempty_strategy_iff_allInternalInhabited (Xf x)).mpr (hSub x))⟩

namespace AczelTree

/-- Constructive witness that every node `X` in an Aczel tree `a : AczelTree.{u}` is decidable
(either empty or inhabited, `Decidable (Nonempty X)`). -/
def AllNodesDecidable : AczelTree.{u} → Type u
  | .mk X f => Decidable (Nonempty X) × (∀ x : X, AllNodesDecidable (f x))

/-- `AllNodesDecidable a` is constructively a subsingleton (proposition-valued in MLTT). -/
instance instSubsingletonAllNodesDecidable :
    ∀ a : AczelTree.{u}, Subsingleton (AllNodesDecidable a)
  | .mk _ _ =>
    ⟨fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ ↦ Prod.ext (Subsingleton.elim d₁ d₂)
      (funext fun x ↦ (instSubsingletonAllNodesDecidable _).elim (h₁ x) (h₂ x))⟩

/-- Type of Aczel trees equipped with a constructive proof-irrelevant witness that all internal
nodes are decidable. -/
abbrev DecidableTree : Type (u + 1) :=
  Σ a : AczelTree.{u}, AllNodesDecidable a

/-- Tree-isomorphism setoid on decidable-node Aczel trees. -/
def decidableIsoSetoid : Setoid DecidableTree.{u} :=
  Setoid.comap Sigma.fst (WType.isoSetoid (id : Type u → Type u))

/-- `Prop`-valued decidable-node predicate on `AczelTree.{u}` (`arXiv:2212.07735v1`, Section 5):
every node `X` in `a` is either empty or inhabited (`IsEmpty X ∨ Nonempty X`). -/
def IsDecidable : AczelTree.{u} → Prop
  | .mk X f => (IsEmpty X ∨ Nonempty X) ∧ ∀ x : X, IsDecidable (f x)

/-- Characterization of `AczelTree.IsDecidable` on a `WType.mk` node. -/
@[simp, grind =]
theorem isDecidable_mk_iff (X : Type u) (f : X → AczelTree.{u}) :
    IsDecidable (WType.mk X f) ↔ (IsEmpty X ∨ Nonempty X) ∧ ∀ x : X, IsDecidable (f x) :=
  Iff.rfl

/-- Equivalence between the `Prop`-valued decidable-node predicate `IsDecidable` and existence of
a constructive `AllNodesDecidable` witness. -/
theorem isDecidable_iff_nonempty_allNodesDecidable (a : AczelTree.{u}) :
    a.IsDecidable ↔ Nonempty (AllNodesDecidable a) := by
  induction a with
  | mk X f ih =>
    constructor
    · rintro ⟨hX, hf⟩
      have hd : Nonempty (Decidable (Nonempty X)) :=
        hX.elim (fun hEmpty ↦ ⟨isFalse fun ⟨x⟩ ↦ hEmpty.false x⟩)
          (fun hNonempty ↦ ⟨isTrue hNonempty⟩)
      exact ⟨⟨Classical.choice hd, fun x ↦ Classical.choice ((ih x).mp (hf x))⟩⟩
    · rintro ⟨⟨d, df⟩⟩
      refine ⟨?_, fun x ↦ (ih x).mpr ⟨df x⟩⟩
      cases d with
      | isFalse hFalse => exact Or.inl ⟨fun x ↦ hFalse ⟨x⟩⟩
      | isTrue hTrue => exact Or.inr hTrue

/-- Subtype of Aczel trees satisfying the `Prop`-valued decidable-node predicate `IsDecidable`. -/
abbrev DecidableSubtypeTree : Type (u + 1) :=
  { a : AczelTree.{u} // a.IsDecidable }

/-- Tree-isomorphism setoid on `DecidableSubtypeTree.{u}`. -/
def decidableSubtypeIsoSetoid : Setoid DecidableSubtypeTree.{u} :=
  Setoid.comap Subtype.val (WType.isoSetoid (id : Type u → Type u))

/-- Canonical-leaf predicate on `AczelTree.{u}`: every empty node uses the canonical empty type
`PEmpty.{u + 1}`. -/
def IsCanonicalLeaf : AczelTree.{u} → Prop
  | .mk X f => (IsEmpty X → X = PEmpty.{u + 1}) ∧ ∀ x : X, IsCanonicalLeaf (f x)

/-- Subtype of Aczel trees whose empty leaves are literally `WType.mk PEmpty PEmpty.elim`. -/
abbrev CanonicalTree : Type (u + 1) :=
  { a : AczelTree.{u} // a.IsCanonicalLeaf }

/-- Embed an Aczel tree `a : AczelTree.{u}` directly into `TypeTree.{u}` without collapsing empty
nodes to `TypeTree.empty`. -/
def toRawTypeTree : AczelTree.{u} → TypeTree.{u}
  | .mk X f => TypeTree.branch X fun x ↦ toRawTypeTree (f x)

/-- Direct embeddings of Aczel trees have no `TypeTree.empty` leaves. -/
theorem toRawTypeTree_hasNoEmptyLeaves :
    ∀ a : AczelTree.{u}, (toRawTypeTree a).HasNoEmptyLeaves
  | .mk _ _ => fun _ ↦ toRawTypeTree_hasNoEmptyLeaves _

/-- Section 5 observation: the naive `Path` type on `toRawTypeTree a` is empty for every
Aczel tree `a`. -/
theorem isEmpty_path_toRawTypeTree (a : AczelTree.{u}) :
    IsEmpty (Path (toRawTypeTree a)) :=
  TypeTree.isEmpty_path_of_hasNoEmptyLeaves (toRawTypeTree_hasNoEmptyLeaves a)

/-- Constructively translate a decidable-node Aczel tree `(a, ha)` back into a `TypeTree.{u}`,
turning empty nodes into `TypeTree.empty`. -/
def ofAczel : (a : AczelTree.{u}) → AllNodesDecidable a → TypeTree.{u}
  | .mk X f, ⟨d, df⟩ =>
    match d with
    | isFalse _ => TypeTree.empty
    | isTrue _ => TypeTree.branch X fun x ↦ ofAczel (f x) (df x)

/-- Classical translation from arbitrary Aczel trees to `TypeTree.{u}`, using classical
decidability of `Nonempty X` at each node. -/
noncomputable def ofAczelClassical : AczelTree.{u} → TypeTree.{u}
  | .mk X f =>
    let _ := Classical.propDecidable (Nonempty X)
    if Nonempty X then TypeTree.branch X fun x ↦ ofAczelClassical (f x) else TypeTree.empty

/-- Classical decidability witness for every Aczel tree `a : AczelTree.{u}`. -/
noncomputable def allNodesDecidableClassical : ∀ a : AczelTree.{u}, AllNodesDecidable a
  | .mk X f =>
    ⟨Classical.propDecidable (Nonempty X), fun x ↦ allNodesDecidableClassical (f x)⟩

/-- Classical `ofAczelClassical` agrees with constructive `ofAczel` on any `AllNodesDecidable`
witness. -/
theorem ofAczelClassical_eq_ofAczel (a : AczelTree.{u}) (ha : AllNodesDecidable a) :
    ofAczelClassical a = ofAczel a ha := by
  induction a with
  | mk X f ih =>
    rcases ha with ⟨d, df⟩
    dsimp only [ofAczelClassical, ofAczel]
    split_ifs with hX
    · cases d with
      | isFalse hFalse => exact False.elim (hFalse hX)
      | isTrue _ => exact congrArg (TypeTree.branch X) (funext fun x ↦ ih x (df x))
    · cases d with
      | isFalse _ => rfl
      | isTrue hTrue => exact False.elim (hX hTrue)

/-- Every `TypeTree` obtained via `ofAczel` has all internal nodes inhabited. -/
theorem ofAczel_allInternalInhabited :
    ∀ (a : AczelTree.{u}) (ha : AllNodesDecidable a), (ofAczel a ha).AllInternalInhabited
  | .mk _ _, ⟨isFalse _, _⟩ => trivial
  | .mk _ f, ⟨isTrue hx, df⟩ =>
    ⟨hx, fun x ↦ ofAczel_allInternalInhabited (f x) (df x)⟩

/-- Constructively pull a `WType.Iso` between decidable Aczel trees back to a `TypeTree.Iso`
between their `ofAczel` translations. -/
def ofAczelIso :
    ∀ {a b : AczelTree.{u}} (ha : AllNodesDecidable a) (hb : AllNodesDecidable b),
      WType.Iso a b → TypeTree.Iso (ofAczel a ha) (ofAczel b hb)
  | .mk _ _, .mk _ _, ⟨isFalse _, _⟩, ⟨isFalse _, _⟩, _ => PUnit.unit
  | .mk _ _, .mk _ _, ⟨isFalse ha, _⟩, ⟨isTrue hy, _⟩, p =>
    False.elim (hy.elim fun y ↦ ha ⟨p.indexEquiv.symm y⟩)
  | .mk _ _, .mk _ _, ⟨isTrue hx, _⟩, ⟨isFalse hb, _⟩, p =>
    False.elim (hx.elim fun x ↦ hb ⟨p.indexEquiv x⟩)
  | .mk _ _, .mk _ _, ⟨isTrue _, df⟩, ⟨isTrue _, dg⟩, p =>
    ⟨p.indexEquiv, fun x ↦ ofAczelIso (df x) (dg (p.indexEquiv x)) (p.childIso x)⟩

end AczelTree

namespace TypeTree

/-- Every `Xt : TypeTree.{u}` with inhabited internal nodes maps under `toAczel` to an Aczel tree
with constructively decidable nodes. -/
def toAczelDecidable :
    ∀ {Xt : TypeTree.{u}}, Xt.AllInternalInhabited → AczelTree.AllNodesDecidable Xt.toAczel
  | .empty, _ => ⟨isFalse fun ⟨x⟩ ↦ x.elim, fun x ↦ x.elim⟩
  | .branch _ _, ⟨hx, hf⟩ => ⟨isTrue hx, fun x ↦ toAczelDecidable (hf x)⟩

/-- Every `Xt : TypeTree.{u}` with inhabited internal nodes maps to a canonical-leaf Aczel tree. -/
theorem toAczel_isCanonicalLeaf :
    ∀ {Xt : TypeTree.{u}}, Xt.AllInternalInhabited → Xt.toAczel.IsCanonicalLeaf
  | .empty, _ => ⟨fun _ ↦ rfl, fun x ↦ x.elim⟩
  | .branch _ _, ⟨⟨x₀⟩, hf⟩ =>
    ⟨fun hEmpty ↦ False.elim (hEmpty.false x₀), fun x ↦ toAczel_isCanonicalLeaf (hf x)⟩

/-- Left inverse (strict equality): `ofAczel` cancels `toAczel` on every inhabited-node
`TypeTree`. -/
theorem ofAczel_toAczel :
    ∀ {Xt : TypeTree.{u}} (h : Xt.AllInternalInhabited),
      AczelTree.ofAczel Xt.toAczel (toAczelDecidable h) = Xt
  | .empty, _ => rfl
  | .branch X _, ⟨_, hf⟩ =>
    congrArg (TypeTree.branch X) (funext fun x ↦ ofAczel_toAczel (hf x))

/-- Every decidable-node Aczel tree `(a, ha)` is canonically isomorphic (`WType.Iso`) to the
Aczel embedding of `ofAczel a ha`. -/
def toAczelOfAczelIso :
    ∀ (a : AczelTree.{u}) (ha : AczelTree.AllNodesDecidable a),
      WType.Iso (AczelTree.ofAczel a ha).toAczel a
  | .mk _ _, ⟨isFalse hEmpty, _⟩ =>
    WType.Iso.mkIso
      { toFun := fun x ↦ x.elim
        invFun := fun x ↦ False.elim (hEmpty ⟨x⟩)
        left_inv := fun x ↦ x.elim
        right_inv := fun x ↦ False.elim (hEmpty ⟨x⟩) }
      fun x ↦ x.elim
  | .mk X f, ⟨isTrue _, df⟩ =>
    WType.Iso.mkIso (Equiv.refl X) fun x ↦ toAczelOfAczelIso (f x) (df x)

private theorem mk_pempty_eq_of_eq {X : Type u} (f : id X → WType (id : Type u → Type u))
    (h : X = PEmpty.{u + 1}) :
    WType.mk (β := id) PEmpty.{u + 1} PEmpty.elim = WType.mk (β := id) X f := by
  subst h; congr; funext x; exact x.elim

/-- On canonical-leaf Aczel trees, `(ofAczel a ha).toAczel = a` holds as a strict equality. -/
theorem toAczel_ofAczel_eq_of_isCanonicalLeaf :
    ∀ (a : AczelTree.{u}) (ha : AczelTree.AllNodesDecidable a),
      AczelTree.IsCanonicalLeaf a → (AczelTree.ofAczel a ha).toAczel = a
  | .mk _ f, ⟨isFalse hEmpty, _⟩, hc => mk_pempty_eq_of_eq f (hc.1 ⟨fun x ↦ hEmpty ⟨x⟩⟩)
  | .mk X f, ⟨isTrue _, df⟩, hc =>
    congrArg (WType.mk (β := id) X)
      (funext fun x ↦ toAczel_ofAczel_eq_of_isCanonicalLeaf (f x) (df x) (hc.2 x))

end TypeTree

/-- Constructive quotient bijection (`arXiv:2212.07735v1`, Section 5): isomorphism classes of
dependent type trees with inhabited internal nodes are in canonical bijection with isomorphism
classes of Aczel trees with decidable internal nodes. -/
def inhabitedIsoQuotientEquivDecidableAczel :
    Quotient TypeTree.inhabitedIsoSetoid.{u} ≃ Quotient AczelTree.decidableIsoSetoid.{u} where
  toFun := Quotient.lift
    (fun t ↦ Quotient.mk AczelTree.decidableIsoSetoid.{u}
      ⟨t.1.toAczel, TypeTree.toAczelDecidable t.2⟩)
    (fun _ _ ⟨p⟩ ↦ Quotient.sound ⟨TypeTree.Iso.toAczelIso p⟩)
  invFun := Quotient.lift
    (fun a ↦ Quotient.mk TypeTree.inhabitedIsoSetoid.{u}
      ⟨AczelTree.ofAczel a.1 a.2, AczelTree.ofAczel_allInternalInhabited a.1 a.2⟩)
    (fun a b ⟨p⟩ ↦ Quotient.sound ⟨AczelTree.ofAczelIso a.2 b.2 p⟩)
  left_inv := Quotient.ind fun t ↦ Quotient.sound (by
    have hEq := TypeTree.ofAczel_toAczel t.2
    change Nonempty
      (TypeTree.Iso (AczelTree.ofAczel t.1.toAczel (TypeTree.toAczelDecidable t.2)) t.1)
    rw [hEq]; exact ⟨TypeTree.Iso.refl t.1⟩)
  right_inv := Quotient.ind fun a ↦ Quotient.sound ⟨TypeTree.toAczelOfAczelIso a.1 a.2⟩

/-- Quotient bijection (`arXiv:2212.07735v1`, Section 5) between isomorphism classes of
inhabited-internal-node `TypeTree`s and isomorphism classes of `IsDecidable`-subtype Aczel
trees. -/
noncomputable def inhabitedIsoQuotientEquivDecidableSubtypeAczel :
    Quotient TypeTree.inhabitedIsoSetoid.{u} ≃
      Quotient AczelTree.decidableSubtypeIsoSetoid.{u} where
  toFun := Quotient.lift
    (fun t ↦ Quotient.mk AczelTree.decidableSubtypeIsoSetoid.{u}
      ⟨t.1.toAczel,
        (AczelTree.isDecidable_iff_nonempty_allNodesDecidable t.1.toAczel).mpr
          ⟨TypeTree.toAczelDecidable t.2⟩⟩)
    (fun _ _ ⟨p⟩ ↦ Quotient.sound ⟨TypeTree.Iso.toAczelIso p⟩)
  invFun := Quotient.lift
    (fun a ↦
      let ha := Classical.choice
        ((AczelTree.isDecidable_iff_nonempty_allNodesDecidable a.1).mp a.2)
      Quotient.mk TypeTree.inhabitedIsoSetoid.{u}
        ⟨AczelTree.ofAczel a.1 ha, AczelTree.ofAczel_allInternalInhabited a.1 ha⟩)
    (fun _ _ ⟨p⟩ ↦ Quotient.sound ⟨AczelTree.ofAczelIso _ _ p⟩)
  left_inv := Quotient.ind fun t ↦ Quotient.sound (by
    have hDecEq :
        Classical.choice ((AczelTree.isDecidable_iff_nonempty_allNodesDecidable t.1.toAczel).mp
          ((AczelTree.isDecidable_iff_nonempty_allNodesDecidable t.1.toAczel).mpr
            ⟨TypeTree.toAczelDecidable t.2⟩)) = TypeTree.toAczelDecidable t.2 :=
      Subsingleton.elim _ _
    have hEq := TypeTree.ofAczel_toAczel t.2
    change Nonempty (TypeTree.Iso (AczelTree.ofAczel t.1.toAczel _) t.1)
    rw [hDecEq, hEq]
    exact ⟨TypeTree.Iso.refl t.1⟩)
  right_inv := Quotient.ind fun a ↦ Quotient.sound ⟨TypeTree.toAczelOfAczelIso a.1 _⟩

/-- Classical subtype bijection (`arXiv:2212.07735v1`, Section 5): dependent type trees with all
internal nodes inhabited are in strict bijection with canonical-leaf Aczel trees. -/
noncomputable def inhabitedTypeTreeEquivCanonicalAczel :
    TypeTree.InhabitedTree.{u} ≃ AczelTree.CanonicalTree.{u} where
  toFun t := ⟨t.1.toAczel, TypeTree.toAczel_isCanonicalLeaf t.2⟩
  invFun a :=
    let ha := AczelTree.allNodesDecidableClassical a.1
    ⟨AczelTree.ofAczel a.1 ha, AczelTree.ofAczel_allInternalInhabited a.1 ha⟩
  left_inv t := Subtype.ext (by
    have hDecEq :
        AczelTree.allNodesDecidableClassical t.1.toAczel = TypeTree.toAczelDecidable t.2 :=
      Subsingleton.elim _ _
    dsimp only; rw [hDecEq]; exact TypeTree.ofAczel_toAczel t.2)
  right_inv a := Subtype.ext
    (TypeTree.toAczel_ofAczel_eq_of_isCanonicalLeaf a.1
      (AczelTree.allNodesDecidableClassical a.1) a.2)

/-- Modified path type (`arXiv:2212.07735v1`, Section 5) for Aczel trees:
`AczelPath (X :: f) = is-empty(X) ⊕ ((x : X) × AczelPath (f x))`. -/
def AczelPath : AczelTree.{u} → Type u
  | .mk X f => (X → PEmpty.{u + 1}) ⊕ Σ x : X, AczelPath (f x)

namespace AczelPath

/-- Equivalence collapsing `(X → PEmpty) ⊕ B` to `PUnit` when `X` is empty and `B` is empty. -/
def sumPEmptyEquivPUnit {X : Type u} {B : Type u} (hEmpty : ¬ Nonempty X) (hB : IsEmpty B) :
    (X → PEmpty.{u + 1}) ⊕ B ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := Sum.inl fun x ↦ False.elim (hEmpty ⟨x⟩)
  left_inv
    | Sum.inl _ => congrArg Sum.inl (funext fun x ↦ False.elim (hEmpty ⟨x⟩))
    | Sum.inr b => False.elim (hB.false b)
  right_inv _ := rfl

/-- Equivalence collapsing `(X → PEmpty) ⊕ B` to `B` when `X` is nonempty. -/
def sumPEmptyEquivRight {X : Type u} {B : Type u} (hx : Nonempty X) :
    (X → PEmpty.{u + 1}) ⊕ B ≃ B where
  toFun
    | Sum.inl g => False.elim (hx.elim fun x ↦ (g x).elim)
    | Sum.inr b => b
  invFun := Sum.inr
  left_inv
    | Sum.inl g => False.elim (hx.elim fun x ↦ (g x).elim)
    | Sum.inr _ => rfl
  right_inv _ := rfl

/-- Push an Aczel path forward along a `WType.Iso` tree isomorphism. -/
def mapPath : ∀ {a b : AczelTree.{u}}, WType.Iso a b → AczelPath a → AczelPath b
  | .mk _ _, .mk _ _, p, Sum.inl hEmpty => Sum.inl fun y ↦ hEmpty (p.indexEquiv.symm y)
  | .mk _ _, .mk _ _, p, Sum.inr ⟨x, xs⟩ => Sum.inr ⟨p.indexEquiv x, mapPath (p.childIso x) xs⟩

/-- Evaluation of `AczelPath.mapPath` on an empty-node leaf witness `Sum.inl`. -/
@[simp, grind =]
theorem mapPath_inl {X Y : Type u} {f : X → AczelTree.{u}} {g : Y → AczelTree.{u}}
    (p : WType.Iso (WType.mk X f : AczelTree.{u}) (WType.mk Y g : AczelTree.{u}))
    (hEmpty : X → PEmpty.{u + 1}) :
    mapPath p (Sum.inl hEmpty : AczelPath (WType.mk X f : AczelTree.{u})) =
      (Sum.inl fun y ↦ hEmpty (p.indexEquiv.symm y) :
        AczelPath (WType.mk Y g : AczelTree.{u})) :=
  rfl

/-- Evaluation of `AczelPath.mapPath` on a recursive branch path `Sum.inr`. -/
@[simp, grind =]
theorem mapPath_inr {X Y : Type u} {f : X → AczelTree.{u}} {g : Y → AczelTree.{u}}
    (p : WType.Iso (WType.mk X f : AczelTree.{u}) (WType.mk Y g : AczelTree.{u}))
    (x : X) (xs : AczelPath (f x)) :
    mapPath p (Sum.inr ⟨x, xs⟩ : AczelPath (WType.mk X f : AczelTree.{u})) =
      (Sum.inr ⟨p.indexEquiv x, mapPath (p.childIso x) xs⟩ :
        AczelPath (WType.mk Y g : AczelTree.{u})) :=
  rfl

private def mkInr {X : Type u} {f : X → AczelTree.{u}} (x : X) (xs : AczelPath (f x)) :
    AczelPath (.mk X f) :=
  Sum.inr ⟨x, xs⟩

private theorem mkInr_mapPath_ext {Y : Type u} {g : Y → AczelTree.{u}}
    {a₀ : AczelTree.{u}} {y₁ y₂ : Y} (hy : y₁ = y₂)
    {p₁ : WType.Iso a₀ (g y₁)} {p₂ : WType.Iso a₀ (g y₂)} (hp : HEq p₁ p₂)
    (xs : AczelPath a₀) :
    mkInr y₁ (mapPath p₁ xs) = mkInr y₂ (mapPath p₂ xs) := by
  subst hy; cases eq_of_heq hp; rfl

private theorem iso_symm_heq {x y₁ y₂ : AczelTree.{u}} (hy : y₁ = y₂)
    {r₁ : WType.Iso x y₁} {r₂ : WType.Iso x y₂} (hr : HEq r₁.symm r₂.symm) : HEq r₁ r₂ := by
  subst hy
  have h := congrArg WType.Iso.symm (eq_of_heq hr)
  rw [WType.Iso.symm_symm, WType.Iso.symm_symm] at h
  exact heq_of_eq h

private theorem childIso_refl_heq (a : AczelTree.{u}) (x : a.head) :
    HEq ((WType.Iso.refl a).childIso x) (WType.Iso.refl (a.child x)) := by
  let occ : WType.ChildOcc (a.child x) a := WType.ChildOcc.mkOcc x (WType.Iso.refl _)
  have hIso : HEq ((WType.Iso.refl a).childOccEquiv (a.child x) occ).iso occ.iso :=
    congr_arg_heq WType.ChildOcc.iso (DFunLike.congr_fun (WType.Iso.childOccEquiv_refl a _) occ)
  rw [WType.Iso.childOccEquiv_mkOcc, WType.ChildOcc.iso_mkOcc, WType.ChildOcc.iso_mkOcc,
    WType.Iso.trans_refl, ← WType.Iso.symm_refl (a.child x)] at hIso
  exact iso_symm_heq (congrArg a.child (DFunLike.congr_fun (WType.Iso.indexEquiv_refl a) x)) hIso

private theorem childIso_trans_heq {a b c : AczelTree.{u}}
    (p : WType.Iso a b) (q : WType.Iso b c) (x : a.head) :
    HEq ((p.trans q).childIso x) ((p.childIso x).trans (q.childIso (p.indexEquiv x))) := by
  let occ : WType.ChildOcc (a.child x) a := WType.ChildOcc.mkOcc x (WType.Iso.refl _)
  have hIso : HEq ((p.trans q).childOccEquiv (a.child x) occ).iso
      ((p.childOccEquiv _).trans (q.childOccEquiv _) occ).iso :=
    congr_arg_heq WType.ChildOcc.iso (DFunLike.congr_fun (WType.Iso.childOccEquiv_trans p q _) occ)
  rw [Equiv.trans_apply, WType.Iso.childOccEquiv_mkOcc, WType.Iso.childOccEquiv_mkOcc,
    WType.Iso.childOccEquiv_mkOcc, WType.ChildOcc.iso_mkOcc, WType.ChildOcc.iso_mkOcc,
    WType.Iso.trans_refl, WType.Iso.trans_refl, ← WType.Iso.symm_trans_rev] at hIso
  exact iso_symm_heq
    (congrArg c.child (DFunLike.congr_fun (WType.Iso.indexEquiv_trans p q) x)) hIso

/-- Identity law `mapPath (WType.Iso.refl a) xs = xs` for `AczelPath.mapPath`. -/
@[simp, grind =]
theorem mapPath_refl :
    ∀ {a : AczelTree.{u}} (xs : AczelPath a), mapPath (WType.Iso.refl a) xs = xs
  | .mk _ _, Sum.inl hEmpty => by dsimp only [mapPath]; rw [WType.Iso.indexEquiv_refl]; rfl
  | .mk _ f, Sum.inr ⟨x, xs⟩ =>
    (mkInr_mapPath_ext (DFunLike.congr_fun (WType.Iso.indexEquiv_refl (.mk _ f)) x)
      (childIso_refl_heq (.mk _ f) x) xs).trans (congrArg (mkInr x) (mapPath_refl xs))

/-- Functoriality of `AczelPath.mapPath` with respect to `WType.Iso` composition. -/
theorem mapPath_trans :
    ∀ {a b c : AczelTree.{u}} (p : WType.Iso a b) (q : WType.Iso b c) (xs : AczelPath a),
      mapPath (p.trans q) xs = mapPath q (mapPath p xs)
  | .mk _ _, .mk _ _, .mk _ _, p, q, Sum.inl hEmpty => by
    dsimp only [mapPath]; rw [WType.Iso.indexEquiv_trans]; rfl
  | .mk _ _, .mk _ _, .mk _ _, p, q, Sum.inr ⟨x, xs⟩ =>
    (mkInr_mapPath_ext (DFunLike.congr_fun (WType.Iso.indexEquiv_trans p q) x)
      (childIso_trans_heq p q x) xs).trans
      (congrArg (mkInr (q.indexEquiv (p.indexEquiv x)))
        (mapPath_trans (p.childIso x) (q.childIso (p.indexEquiv x)) xs))

/-- Path equivalence `AczelPath a ≃ AczelPath b` induced by an Aczel tree isomorphism
`WType.Iso a b`. -/
def pathEquiv {a b : AczelTree.{u}} (p : WType.Iso a b) : AczelPath a ≃ AczelPath b where
  toFun := mapPath p
  invFun := mapPath p.symm
  left_inv xs := by rw [← mapPath_trans p p.symm xs, WType.Iso.trans_symm p, mapPath_refl]
  right_inv ys := by rw [← mapPath_trans p.symm p ys, WType.Iso.symm_trans p, mapPath_refl]

end AczelPath

/-- Constructive equivalence relating naive `Path Xt` on an inhabited-node `TypeTree` to
`AczelPath Xt.toAczel`. -/
def pathEquivAczelPathToAczel :
    ∀ {Xt : TypeTree.{u}}, Xt.AllInternalInhabited → (Path Xt ≃ AczelPath Xt.toAczel)
  | .empty, _ =>
    (AczelPath.sumPEmptyEquivPUnit (X := PEmpty.{u + 1}) (fun ⟨x⟩ ↦ x.elim)
      ⟨fun ⟨x, _⟩ ↦ x.elim⟩).symm
  | .branch _ _, ⟨hx, hf⟩ =>
    (Equiv.sigmaCongrRight fun x ↦ pathEquivAczelPathToAczel (hf x)).trans
      (AczelPath.sumPEmptyEquivRight hx).symm

/-- Naturality of `pathEquivAczelPathToAczel` with respect to tree isomorphisms: transporting a
path along `TypeTree.Iso.mapPath p` and converting to `AczelPath` agrees with converting first and
transporting along `AczelPath.mapPath p.toAczelIso`. -/
theorem pathEquivAczelPathToAczel_mapPath :
    ∀ {t₁ t₂ : TypeTree.{u}} (ht₁ : t₁.AllInternalInhabited) (ht₂ : t₂.AllInternalInhabited)
      (p : TypeTree.Iso t₁ t₂) (xs : Path t₁),
      pathEquivAczelPathToAczel ht₂ (TypeTree.Iso.mapPath p xs) =
        AczelPath.mapPath p.toAczelIso (pathEquivAczelPathToAczel ht₁ xs)
  | .empty, .empty, _, _, _, _ => congrArg Sum.inl (Subsingleton.elim _ _)
  | .empty, .branch _ _, _, _, p, _ => p.elim
  | .branch _ _, .empty, _, _, p, _ => p.elim
  | .branch _ _, .branch _ Yf, ⟨_, hf⟩, ⟨_, hg⟩, ⟨e, h⟩, ⟨x, xs⟩ =>
    (congrArg (AczelPath.mkInr (f := fun y ↦ (Yf y).toAczel) (e x))
      (pathEquivAczelPathToAczel_mapPath (hf x) (hg (e x)) (h x) xs)).trans
      (AczelPath.mkInr_mapPath_ext (g := fun y ↦ (Yf y).toAczel)
        (DFunLike.congr_fun (TypeTree.Iso.indexEquiv_toAczelIso e h) x)
        (TypeTree.Iso.childIso_toAczelIso e h x) (pathEquivAczelPathToAczel (hf x) xs)).symm

/-- Constructive equivalence relating `AczelPath a` on a decidable Aczel tree to
`Path (ofAczel a ha)`. -/
def aczelPathEquivPathOfAczel :
    ∀ (a : AczelTree.{u}) (ha : AczelTree.AllNodesDecidable a),
      AczelPath a ≃ Path (AczelTree.ofAczel a ha)
  | .mk _ _, ⟨isFalse hEmpty, _⟩ =>
    AczelPath.sumPEmptyEquivPUnit hEmpty ⟨fun ⟨x, _⟩ ↦ hEmpty ⟨x⟩⟩
  | .mk _ f, ⟨isTrue hx, df⟩ =>
    (AczelPath.sumPEmptyEquivRight hx).trans
      (Equiv.sigmaCongrRight fun x ↦ aczelPathEquivPathOfAczel (f x) (df x))

/-- Naturality of `aczelPathEquivPathOfAczel` with respect to tree isomorphisms: transporting an
Aczel path along `AczelPath.mapPath p` and converting to `Path` agrees with converting first and
transporting along `TypeTree.Iso.mapPath (ofAczelIso ha hb p)`. -/
theorem aczelPathEquivPathOfAczel_mapPath :
    ∀ {a b : AczelTree.{u}} (ha : AczelTree.AllNodesDecidable a)
      (hb : AczelTree.AllNodesDecidable b) (p : WType.Iso a b) (xs : AczelPath a),
      aczelPathEquivPathOfAczel b hb (AczelPath.mapPath p xs) =
        TypeTree.Iso.mapPath (AczelTree.ofAczelIso ha hb p)
          (aczelPathEquivPathOfAczel a ha xs)
  | .mk _ _, .mk _ _, ⟨isFalse _, _⟩, ⟨isFalse _, _⟩, _, Sum.inl _ => rfl
  | .mk _ _, .mk _ _, ⟨isFalse ha, _⟩, ⟨isFalse _, _⟩, _, Sum.inr ⟨x, _⟩ =>
    False.elim (ha ⟨x⟩)
  | .mk _ _, .mk _ _, ⟨isFalse ha, _⟩, ⟨isTrue hy, _⟩, p, _ =>
    False.elim (hy.elim fun y ↦ ha ⟨p.indexEquiv.symm y⟩)
  | .mk _ _, .mk _ _, ⟨isTrue hx, _⟩, ⟨isFalse hb, _⟩, p, _ =>
    False.elim (hx.elim fun x ↦ hb ⟨p.indexEquiv x⟩)
  | .mk _ _, .mk _ _, ⟨isTrue hx, _⟩, ⟨isTrue _, _⟩, _, Sum.inl g =>
    False.elim (hx.elim fun x ↦ (g x).elim)
  | .mk _ _, .mk _ g, ⟨isTrue _, df⟩, ⟨isTrue _, dg⟩, p, Sum.inr ⟨x, xs⟩ =>
    congrArg (Path.cons (Xf := fun y ↦ AczelTree.ofAczel (g y) (dg y)) (p.indexEquiv x))
      (aczelPathEquivPathOfAczel_mapPath (df x) (dg (p.indexEquiv x)) (p.childIso x) xs)

private theorem eq_mp_path_branch {X : Type u} {Yf Xf : X → TypeTree.{u}}
    (hTree : TypeTree.branch X Yf = TypeTree.branch X Xf)
    (hChild : ∀ x : X, Yf x = Xf x)
    (x : X) (tail : Path (Yf x)) :
    Eq.mp (congrArg Path hTree) (⟨x, tail⟩ : Path (.branch X Yf)) =
      (⟨x, Eq.mp (congrArg Path (hChild x)) tail⟩ : Path (.branch X Xf)) := by
  have hFun : Yf = Xf := funext hChild
  subst hFun
  rw [Subsingleton.elim hTree rfl, Subsingleton.elim (hChild x) rfl]
  rfl

/-- Round-trip path coherence along `TypeTree.ofAczel_toAczel`: converting `xs : Path Xt` to
`AczelPath Xt.toAczel` and back via `ofAczel` recovers `xs`. -/
theorem aczelPathEquivPathOfAczel_pathEquivAczelPathToAczel :
    ∀ {Xt : TypeTree.{u}} (h : Xt.AllInternalInhabited) (xs : Path Xt),
      Eq.mp (congrArg Path (TypeTree.ofAczel_toAczel h))
        (aczelPathEquivPathOfAczel Xt.toAczel (TypeTree.toAczelDecidable h)
          (pathEquivAczelPathToAczel h xs)) = xs
  | .empty, _, _ => rfl
  | .branch X Xf, ⟨hx, hf⟩, ⟨x, xs⟩ =>
    (eq_mp_path_branch (TypeTree.ofAczel_toAczel (Xt := .branch X Xf) ⟨hx, hf⟩)
        (fun z ↦ TypeTree.ofAczel_toAczel (hf z)) x
        (aczelPathEquivPathOfAczel (Xf x).toAczel (TypeTree.toAczelDecidable (hf x))
          (pathEquivAczelPathToAczel (hf x) xs))).trans
      (congrArg (Path.cons x) (aczelPathEquivPathOfAczel_pathEquivAczelPathToAczel (hf x) xs))

/-- Round-trip path coherence along `TypeTree.toAczelOfAczelIso`: converting `xs : AczelPath a`
to `Path (ofAczel a ha)` and back via `toAczel` recovers `xs`. -/
theorem pathEquivAczelPathToAczel_aczelPathEquivPathOfAczel :
    ∀ (a : AczelTree.{u}) (ha : AczelTree.AllNodesDecidable a) (xs : AczelPath a),
      AczelPath.mapPath (TypeTree.toAczelOfAczelIso a ha)
        (pathEquivAczelPathToAczel (AczelTree.ofAczel_allInternalInhabited a ha)
          (aczelPathEquivPathOfAczel a ha xs)) = xs
  | .mk _ _, ⟨isFalse hEmpty, _⟩, Sum.inl _ =>
    congrArg Sum.inl (funext fun x ↦ False.elim (hEmpty ⟨x⟩))
  | .mk _ _, ⟨isFalse hEmpty, _⟩, Sum.inr ⟨x, _⟩ =>
    False.elim (hEmpty ⟨x⟩)
  | .mk _ _, ⟨isTrue hx, _⟩, Sum.inl g =>
    False.elim (hx.elim fun x ↦ (g x).elim)
  | .mk X f, ⟨isTrue _, df⟩, Sum.inr ⟨x, xs⟩ =>
    congrArg (fun t : AczelPath (f x) ↦ (Sum.inr ⟨x, t⟩ : AczelPath (.mk X f)))
      (pathEquivAczelPathToAczel_aczelPathEquivPathOfAczel (f x) (df x) xs)

namespace TypeTree

/-- Constructive pruning of empty internal branches (`arXiv:2212.07735v1`, Section 5): restricts
each branching node `X` to those moves `x : X` whose subtree admits at least one path, without
requiring decidability of the internal nodes of `Xt`. -/
def prune : TypeTree.{u} → TypeTree.{u}
  | .empty => .empty
  | .branch X Xf => .branch { x : X // Nonempty (Path (Xf x)) } fun x ↦ prune (Xf x.1)

/-- Evaluation of `TypeTree.prune` on the empty tree. -/
@[simp, grind =]
theorem prune_empty : (TypeTree.empty : TypeTree.{u}).prune = .empty :=
  rfl

/-- Evaluation of `TypeTree.prune` on a branching tree. -/
@[simp, grind =]
theorem prune_branch (X : Type u) (Xf : X → TypeTree.{u}) :
    (TypeTree.branch X Xf).prune =
      .branch { x : X // Nonempty (Path (Xf x)) } fun x ↦ (Xf x.1).prune :=
  rfl

/-- Constructive path equivalence between any `TypeTree` and its pruned tree `Xt.prune`. -/
def pathPruneEquiv : ∀ Xt : TypeTree.{u}, Path Xt ≃ Path Xt.prune
  | .empty => Equiv.refl PUnit.{u + 1}
  | .branch _ Xf =>
    { toFun := fun ⟨x, xs⟩ ↦ ⟨⟨x, ⟨xs⟩⟩, pathPruneEquiv (Xf x) xs⟩
      invFun := fun ⟨⟨x, _⟩, ys⟩ ↦ ⟨x, (pathPruneEquiv (Xf x)).symm ys⟩
      left_inv := fun ⟨x, xs⟩ ↦ Sigma.ext rfl (heq_of_eq ((pathPruneEquiv (Xf x)).left_inv xs))
      right_inv := fun ⟨⟨x, _⟩, ys⟩ ↦
        Sigma.ext (Subtype.ext rfl) (heq_of_eq ((pathPruneEquiv (Xf x)).right_inv ys)) }

/-- Functorial action of `TypeTree.prune` on tree isomorphisms `TypeTree.Iso`. -/
def Iso.prune : ∀ {t₁ t₂ : TypeTree.{u}}, Iso t₁ t₂ → Iso t₁.prune t₂.prune
  | .empty, .empty, _ => PUnit.unit
  | .empty, .branch _ _, p => p.elim
  | .branch _ _, .empty, p => p.elim
  | .branch _ Xf, .branch _ Yf, ⟨e, h⟩ =>
    let eSub : { x // Nonempty (Path (Xf x)) } ≃ { y // Nonempty (Path (Yf y)) } :=
      { toFun := fun x ↦ ⟨e x.1, x.2.map (Iso.pathEquiv (h x.1))⟩
        invFun := fun y ↦ ⟨e.symm y.1, y.2.map fun ys ↦
          (Iso.pathEquiv (h (e.symm y.1))).symm
            (Eq.mp (congrArg Path (congrArg Yf (e.apply_symm_apply y.1).symm)) ys)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    ⟨eSub, fun x ↦ Iso.prune (h x.1)⟩

/-- Constructive idempotence up to tree isomorphism: `Xt.prune.prune` is canonically isomorphic
(`TypeTree.Iso`) to `Xt.prune`. -/
def prunePruneIso : ∀ Xt : TypeTree.{u}, Iso Xt.prune.prune Xt.prune
  | .empty => PUnit.unit
  | .branch _ Xf =>
    let eRoot :
        { p : { x // Nonempty (Path (Xf x)) } // Nonempty (Path (prune (Xf p.1))) } ≃
          { x // Nonempty (Path (Xf x)) } :=
      { toFun := fun p ↦ p.1
        invFun := fun x ↦ ⟨x, x.2.map (pathPruneEquiv (Xf x.1))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    ⟨eRoot, fun p ↦ prunePruneIso (Xf p.1.1)⟩

/-- Constructive quotient-level idempotence of `prune`: `[Xt.prune.prune] = [Xt.prune]` in
`Quotient TypeTree.isoSetoid`. -/
theorem quotient_prune_idem (Xt : TypeTree.{u}) :
    Quotient.mk isoSetoid Xt.prune.prune = Quotient.mk isoSetoid Xt.prune :=
  Quotient.sound ⟨prunePruneIso Xt⟩

/-- Path coherence for constructive idempotence of `TypeTree.prune`: transporting the
double-pruned path `pathPruneEquiv Xt.prune (pathPruneEquiv Xt xs)` along `prunePruneIso Xt`
recovers `pathPruneEquiv Xt xs`. -/
theorem prunePruneIso_pathEquiv_pathPruneEquiv :
    ∀ (Xt : TypeTree.{u}) (xs : Path Xt),
      Iso.mapPath (prunePruneIso Xt) (pathPruneEquiv Xt.prune (pathPruneEquiv Xt xs)) =
        pathPruneEquiv Xt xs
  | .empty, _ => rfl
  | .branch X Xf, ⟨x, xs⟩ =>
    congrArg
      (Path.cons (X := { y : X // Nonempty (Path (Xf y)) }) (Xf := fun p ↦ (Xf p.1).prune)
        ⟨x, ⟨xs⟩⟩)
      (prunePruneIso_pathEquiv_pathPruneEquiv (Xf x) xs)

/-- Characterization of inhabited internal nodes after pruning: `Xt.prune.AllInternalInhabited`
holds if and only if `Xt` has at least one path. -/
theorem allInternalInhabited_prune_iff_nonempty_path :
    ∀ Xt : TypeTree.{u}, Xt.prune.AllInternalInhabited ↔ Nonempty (Path Xt)
  | .empty => ⟨fun _ ↦ ⟨Path.empty⟩, fun _ ↦ trivial⟩
  | .branch _ Xf =>
    ⟨fun ⟨⟨⟨x, ⟨xs⟩⟩⟩, _⟩ ↦ ⟨Path.cons x xs⟩,
     fun ⟨⟨x, xs⟩⟩ ↦ ⟨⟨⟨x, ⟨xs⟩⟩⟩, fun y ↦
       (allInternalInhabited_prune_iff_nonempty_path (Xf y.1)).mpr y.2⟩⟩

/-- Section 5 result: if a type tree `Xt` admits at least one path, then all internal nodes of
`Xt.prune` are inhabited. -/
theorem allInternalInhabited_prune_of_nonempty_path {Xt : TypeTree.{u}}
    (h : Nonempty (Path Xt)) : Xt.prune.AllInternalInhabited :=
  (allInternalInhabited_prune_iff_nonempty_path Xt).mpr h

/-- Concrete sharpness witness: a tree with one live leaf (`true ↦ []`) and one dead empty
internal node (`false ↦ Empty :: ...`), showing `prune` is genuinely needed when passing from
`Nonempty (Path Xt)` to `AllInternalInhabited`. -/
def deadBranchExample : TypeTree.{0} :=
  TypeTree.branch Bool fun b ↦ if b then TypeTree.empty else TypeTree.branch Empty Empty.elim

/-- `deadBranchExample` has a path along its `true` branch. -/
theorem nonempty_path_deadBranchExample : Nonempty (Path deadBranchExample) :=
  ⟨Path.cons true Path.empty⟩

/-- `deadBranchExample` fails `AllInternalInhabited` because its `false` subtree has an empty
internal node. -/
theorem not_allInternalInhabited_deadBranchExample : ¬ deadBranchExample.AllInternalInhabited :=
  fun ⟨_, hSub⟩ ↦ (hSub false).1.elim fun e ↦ e.elim

/-- Pruning `deadBranchExample` eliminates the dead empty branch and restores
`AllInternalInhabited`. -/
theorem allInternalInhabited_prune_deadBranchExample :
    deadBranchExample.prune.AllInternalInhabited :=
  allInternalInhabited_prune_of_nonempty_path nonempty_path_deadBranchExample

end TypeTree

/-! ### Concrete two-level dependent benchmark witnesses -/

/-- Aczel tree translation of the concrete two-level dependent tree `twoLevelTree`. -/
def twoLevelAczelTree : AczelTree.{0} := twoLevelTree.toAczel

/-- Positive two-level benchmark witness: every internal node of `twoLevelTree` (`Bool` at the
root, `Fin 2` on `false`, `Fin 3` on `true`) is inhabited. -/
theorem twoLevelTree_allInternalInhabited : twoLevelTree.AllInternalInhabited :=
  ⟨⟨true⟩, fun | false => ⟨⟨(0 : Fin 2)⟩, fun _ ↦ trivial⟩ | true => ⟨⟨(0 : Fin 3)⟩,
    fun _ ↦ trivial⟩⟩

/-- Negative two-level benchmark witness: `twoLevelTree` has depth-two `TypeTree.empty` leaves, so
it does not satisfy `HasNoEmptyLeaves`. -/
theorem not_hasNoEmptyLeaves_twoLevelTree : ¬ twoLevelTree.HasNoEmptyLeaves :=
  fun h ↦ h false (0 : Fin 2)

/-- Canonical-leaf verification on `twoLevelAczelTree`: every empty leaf in `twoLevelTree.toAczel`
uses `PEmpty`. -/
theorem twoLevelAczelTree_isCanonicalLeaf : twoLevelAczelTree.IsCanonicalLeaf :=
  TypeTree.toAczel_isCanonicalLeaf twoLevelTree_allInternalInhabited

/-- Explicit round-trip verification for `inhabitedTypeTreeEquivCanonicalAczel` on the two-level
dependent witness `⟨twoLevelTree, twoLevelTree_allInternalInhabited⟩`. -/
theorem inhabitedTypeTreeEquivCanonicalAczel_roundTrip_twoLevelTree :
    inhabitedTypeTreeEquivCanonicalAczel.symm
      (inhabitedTypeTreeEquivCanonicalAczel ⟨twoLevelTree, twoLevelTree_allInternalInhabited⟩) =
      ⟨twoLevelTree, twoLevelTree_allInternalInhabited⟩ :=
  inhabitedTypeTreeEquivCanonicalAczel.left_inv ⟨twoLevelTree, twoLevelTree_allInternalInhabited⟩

/-- Concrete path correspondence witness evaluating `pathEquivAczelPathToAczel` on
`twoLevelPathTrue`. -/
theorem pathEquivAczelPathToAczel_twoLevelPathTrue :
    pathEquivAczelPathToAczel twoLevelTree_allInternalInhabited twoLevelPathTrue =
      (Sum.inr ⟨true, Sum.inr ⟨(2 : Fin 3), Sum.inl PEmpty.elim⟩⟩ :
        AczelPath twoLevelAczelTree) := by
  rw [twoLevelPathTrue_def]
  exact congrArg
    (fun p : PEmpty → PEmpty ↦
      (Sum.inr ⟨true, Sum.inr ⟨(2 : Fin 3), Sum.inl p⟩⟩ : AczelPath twoLevelAczelTree))
    (funext fun x ↦ x.elim)

end Papers.arxiv_2212_07735
