module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v1),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Logic.Equiv.Defs

/-!
# Dependent Type Trees, Paths, and Structured Type Trees

This module formalizes Section 2 (`\label{sec:dtt}`) of Martín Escardó and Paulo Oliva,
*"Higher-order Games with Dependent Types"* (`arXiv:2212.07735v1`), developing dependent type
trees, paths through type trees, and the general construction of structured type trees.

## Main declarations

- `Papers.«arxiv-2212.07735».TypeTree`: the inductive type of well-founded dependent type trees
  with empty tree constructor `TypeTree.empty` (`[]`), curried branching constructor
  `TypeTree.branch X Xf` (`X :: Xf`), and uncurried constructor `TypeTree.branchSigma`.
- `Papers.«arxiv-2212.07735».Path`: paths on a dependent type tree, with empty path `Path.empty`,
  cons path `Path.cons`, projections `Path.head` and `Path.tail`, and canonical equivalences
  `Path.emptyEquiv` and `Path.branchEquiv`.
- `Papers.«arxiv-2212.07735».Structure`: structured type trees `Structure S Xt` attaching a
  structure `S X` to every internal node `X` of `Xt`, with `Structure.empty`, `Structure.cons`,
  projections `Structure.head` and `Structure.forest`, functorial mapping `Structure.map`,
  and canonical equivalences `Structure.emptyEquiv` and `Structure.branchEquiv`.

## Source correspondence

- `DTT.tex`, Section 2 (`\label{sec:dtt}`):
  - Definition (Dependent type trees): `Papers.«arxiv-2212.07735».TypeTree`,
    `Papers.«arxiv-2212.07735».TypeTree.branchSigma`
  - Definition (Paths): `Papers.«arxiv-2212.07735».Path`, `Papers.«arxiv-2212.07735».Path.empty`,
    `Papers.«arxiv-2212.07735».Path.cons`, `Papers.«arxiv-2212.07735».Path.head`,
    `Papers.«arxiv-2212.07735».Path.tail`
  - Definition (`\label{def-tree-structure}`, Trees with structure):
    `Papers.«arxiv-2212.07735».Structure`, `Papers.«arxiv-2212.07735».Structure.empty`,
    `Papers.«arxiv-2212.07735».Structure.cons`, `Papers.«arxiv-2212.07735».Structure.head`,
    `Papers.«arxiv-2212.07735».Structure.forest`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

universe u v w

/-- Dependent type trees (`Tree` in `arXiv:2212.07735v1`): a tree is either the empty tree
`TypeTree.empty` (`[]`), or a branching node `TypeTree.branch X Xf` (`X :: Xf`) consisting of
a root type `X : Type u` of available moves and a forest `Xf : X → TypeTree.{u}` of subtrees. -/
inductive TypeTree : Type (u + 1)
  | empty : TypeTree
  | branch (X : Type u) (Xf : X → TypeTree) : TypeTree

namespace TypeTree

/-- Uncurried branching constructor `(X : Type u) × (X → TypeTree.{u}) → TypeTree.{u}`
taking a dependent pair `⟨X, Xf⟩` to `TypeTree.branch X Xf`. -/
def branchSigma : (Σ X : Type u, X → TypeTree.{u}) → TypeTree.{u}
  | ⟨X, Xf⟩ => .branch X Xf

@[simp, grind =]
theorem branchSigma_mk (X : Type u) (Xf : X → TypeTree.{u}) :
    branchSigma ⟨X, Xf⟩ = .branch X Xf :=
  rfl

/-- Root type of a non-empty type tree `branch X Xf`, returning `PUnit.{u + 1}` on `empty`. -/
def root : TypeTree.{u} → Type u
  | .empty => PUnit.{u + 1}
  | .branch X _ => X

@[simp, grind =]
theorem root_empty : (TypeTree.empty : TypeTree.{u}).root = PUnit.{u + 1} :=
  rfl

@[simp, grind =]
theorem root_branch (X : Type u) (Xf : X → TypeTree.{u}) :
    (TypeTree.branch X Xf).root = X :=
  rfl

/-- Forest of immediate subtrees at a type tree node. -/
def children : (t : TypeTree.{u}) → t.root → TypeTree.{u}
  | .empty, _ => .empty
  | .branch _ Xf, x => Xf x

@[simp, grind =]
theorem children_branch (X : Type u) (Xf : X → TypeTree.{u}) (x : X) :
    (TypeTree.branch X Xf).children x = Xf x :=
  rfl

@[simp, grind =]
theorem children_empty (x : (TypeTree.empty : TypeTree.{u}).root) :
    (TypeTree.empty : TypeTree.{u}).children x = .empty :=
  rfl

end TypeTree

/-- The type of paths in a dependent type tree `Xt : TypeTree.{u}`, defined recursively on `Xt`:
`Path .empty` is the unit type `PUnit.{u + 1}` and `Path (.branch X Xf)` is the dependent sum
`(x : X) × Path (Xf x)`. -/
def Path : TypeTree.{u} → Type u
  | .empty => PUnit.{u + 1}
  | .branch X Xf => Σ x : X, Path (Xf x)

namespace Path

/-- The unique path `<>` in the empty type tree `TypeTree.empty`. -/
def empty : Path .empty :=
  PUnit.unit

/-- Unfolding identity for `Path .empty`. -/
theorem empty_type_def : Path .empty = PUnit.{u + 1} :=
  rfl

/-- Unfolding identity for `Path (.branch X Xf)`. -/
theorem branch_type_def (X : Type u) (Xf : X → TypeTree.{u}) :
    Path (.branch X Xf) = (Σ x : X, Path (Xf x)) :=
  rfl

/-- Cons a move `x : X` and a tail path `xs : Path (Xf x)` into a path in `X :: Xf`. -/
def cons {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    Path (.branch X Xf) :=
  ⟨x, xs⟩

/-- Uncurried path constructor `(x : X) × Path (Xf x) → Path (X :: Xf)` (`(-) :: (-)` in
`arXiv:2212.07735v1`, Section 2). -/
def consSigma {X : Type u} {Xf : X → TypeTree.{u}} :
    (Σ x : X, Path (Xf x)) → Path (.branch X Xf)
  | ⟨x, xs⟩ => cons x xs

@[simp, grind =]
theorem consSigma_mk {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    consSigma ⟨x, xs⟩ = cons x xs :=
  rfl

/-- The first move (head) of a path in a branching tree `X :: Xf`. -/
def head {X : Type u} {Xf : X → TypeTree.{u}} : Path (.branch X Xf) → X
  | ⟨x, _⟩ => x

/-- The remaining path (tail) after the head move of a path in `X :: Xf`. -/
def tail {X : Type u} {Xf : X → TypeTree.{u}} (xs : Path (.branch X Xf)) :
    Path (Xf xs.head) :=
  xs.2

@[simp, grind =]
theorem head_cons {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    (cons x xs).head = x :=
  rfl

@[simp, grind =]
theorem tail_cons {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    (cons x xs).tail = xs :=
  rfl

@[simp, grind =]
theorem cons_head_tail {X : Type u} {Xf : X → TypeTree.{u}} (xs : Path (.branch X Xf)) :
    cons xs.head xs.tail = xs :=
  rfl

/-- Every path in the empty type tree `TypeTree.empty` equals `Path.empty`. -/
theorem eq_empty (xs : Path (.empty : TypeTree.{u})) : xs = Path.empty :=
  rfl

/-- The empty tree has a unique path. -/
instance instUniqueEmpty : Unique (Path (.empty : TypeTree.{u})) where
  default := Path.empty
  uniq := eq_empty

/-- Canonical equivalence identifying `Path .empty` with `PUnit.{u + 1}`. -/
def emptyEquiv : Path (.empty : TypeTree.{u}) ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := Path.empty
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence identifying `Path (.branch X Xf)` with `Σ x : X, Path (Xf x)`. -/
def branchEquiv (X : Type u) (Xf : X → TypeTree.{u}) :
    Path (.branch X Xf) ≃ Σ x : X, Path (Xf x) where
  toFun xs := ⟨xs.head, xs.tail⟩
  invFun p := cons p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem branchEquiv_cons {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    branchEquiv X Xf (cons x xs) = ⟨x, xs⟩ :=
  rfl

@[simp, grind =]
theorem branchEquiv_symm_mk {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    (branchEquiv X Xf).symm ⟨x, xs⟩ = cons x xs :=
  rfl

/-- Induction principle on paths mirroring the constructors `Path.empty` and `Path.cons`. -/
def recOn' {motive : ∀ t : TypeTree.{u}, Path t → Sort w}
    (hEmpty : motive .empty Path.empty)
    (hBranch : ∀ {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)),
      motive (Xf x) xs → motive (.branch X Xf) (cons x xs)) :
    ∀ {t : TypeTree.{u}} (xs : Path t), motive t xs
  | .empty, _ => hEmpty
  | .branch _ _, ⟨x, xs⟩ => hBranch x xs (recOn' hEmpty hBranch xs)

@[simp, grind =]
theorem recOn'_empty {motive : ∀ t : TypeTree.{u}, Path t → Sort w}
    (hEmpty : motive .empty Path.empty)
    (hBranch : ∀ {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)),
      motive (Xf x) xs → motive (.branch X Xf) (cons x xs)) :
    recOn' hEmpty hBranch (Path.empty : Path .empty) = hEmpty :=
  rfl

@[simp, grind =]
theorem recOn'_cons {motive : ∀ t : TypeTree.{u}, Path t → Sort w}
    (hEmpty : motive .empty Path.empty)
    (hBranch : ∀ {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)),
      motive (Xf x) xs → motive (.branch X Xf) (cons x xs))
    {X : Type u} {Xf : X → TypeTree.{u}} (x : X) (xs : Path (Xf x)) :
    recOn' hEmpty hBranch (cons x xs) = hBranch x xs (recOn' hEmpty hBranch xs) :=
  rfl

end Path

/-- The type `Structure S Xt` of trees over `Xt : TypeTree.{u}` equipped with a structure
`S : Type u → Type v` at each internal node (`structure (S, Xt)` in `arXiv:2212.07735v1`). -/
def Structure (S : Type u → Type v) : TypeTree.{u} → Type (max u v)
  | .empty => PUnit.{max u v + 1}
  | .branch X Xf => S X × ((x : X) → Structure S (Xf x))

namespace Structure

/-- The unique empty structured tree `[] : Structure S .empty`. -/
def empty (S : Type u → Type v) : Structure S .empty :=
  PUnit.unit

/-- Unfolding identity for `Structure S .empty`. -/
theorem empty_type_def (S : Type u → Type v) : Structure S .empty = PUnit.{max u v + 1} :=
  rfl

/-- Unfolding identity for `Structure S (.branch X Xf)`. -/
theorem branch_type_def (S : Type u → Type v) (X : Type u) (Xf : X → TypeTree.{u}) :
    Structure S (.branch X Xf) = (S X × ((x : X) → Structure S (Xf x))) :=
  rfl

/-- Combine a root structure `s : S X` and a forest of structured subtrees `sf` into a
structured tree over `X :: Xf`. -/
def cons {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    (s : S X) (sf : ∀ x : X, Structure S (Xf x)) : Structure S (.branch X Xf) :=
  (s, sf)

/-- Root structure attached to the node `X` of a branching structured tree. -/
def head {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}} :
    Structure S (.branch X Xf) → S X
  | (s, _) => s

/-- Forest of structured subtrees indexed by moves `x : X`. -/
def forest {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}} :
    Structure S (.branch X Xf) → ∀ x : X, Structure S (Xf x)
  | (_, sf) => sf

@[simp, grind =]
theorem head_cons {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    (s : S X) (sf : ∀ x : X, Structure S (Xf x)) :
    (cons s sf).head = s :=
  rfl

@[simp, grind =]
theorem forest_cons {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    (s : S X) (sf : ∀ x : X, Structure S (Xf x)) :
    (cons s sf).forest = sf :=
  rfl

@[simp, grind =]
theorem cons_head_forest {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    (st : Structure S (.branch X Xf)) :
    cons st.head st.forest = st :=
  rfl

/-- Every structured tree over the empty type tree `TypeTree.empty` equals `Structure.empty S`. -/
theorem eq_empty {S : Type u → Type v} (st : Structure S (.empty : TypeTree.{u})) :
    st = empty S :=
  rfl

/-- Extensionality for structured trees over a branching tree `branch X Xf`. -/
theorem ext_branch {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    {st₁ st₂ : Structure S (.branch X Xf)}
    (hHead : st₁.head = st₂.head) (hForest : ∀ x : X, st₁.forest x = st₂.forest x) :
    st₁ = st₂ := by
  rcases st₁ with ⟨s₁, sf₁⟩
  rcases st₂ with ⟨s₂, sf₂⟩
  change s₁ = s₂ at hHead
  have hFun : sf₁ = sf₂ := funext hForest
  subst hHead
  subst hFun
  rfl

/-- The empty tree admits a unique structured tree for any structure `S`. -/
instance instUniqueEmpty (S : Type u → Type v) : Unique (Structure S (.empty : TypeTree.{u})) where
  default := empty S
  uniq := eq_empty

/-- Canonical equivalence identifying `Structure S .empty` with `PUnit.{max u v + 1}`. -/
def emptyEquiv (S : Type u → Type v) :
    Structure S (.empty : TypeTree.{u}) ≃ PUnit.{max u v + 1} where
  toFun _ := PUnit.unit
  invFun _ := empty S
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence identifying `Structure S (.branch X Xf)` with
`S X × ((x : X) → Structure S (Xf x))`. -/
def branchEquiv (S : Type u → Type v) (X : Type u) (Xf : X → TypeTree.{u}) :
    Structure S (.branch X Xf) ≃ S X × ((x : X) → Structure S (Xf x)) where
  toFun st := (st.head, st.forest)
  invFun p := cons p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem branchEquiv_cons {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    (s : S X) (sf : ∀ x : X, Structure S (Xf x)) :
    branchEquiv S X Xf (cons s sf) = (s, sf) :=
  rfl

@[simp, grind =]
theorem branchEquiv_symm_mk {S : Type u → Type v} {X : Type u} {Xf : X → TypeTree.{u}}
    (s : S X) (sf : ∀ x : X, Structure S (Xf x)) :
    (branchEquiv S X Xf).symm (s, sf) = cons s sf :=
  rfl

/-- Covariant map pushing a structured tree along a levelwise transformation
`f : ∀ X : Type u, S X → T X`. -/
def map {S : Type u → Type v} {T : Type u → Type w}
    (f : ∀ X : Type u, S X → T X) : ∀ {t : TypeTree.{u}}, Structure S t → Structure T t
  | .empty, _ => empty T
  | .branch X _, (s, sf) => cons (f X s) fun x ↦ map f (sf x)

@[simp, grind =]
theorem map_empty {S : Type u → Type v} {T : Type u → Type w}
    (f : ∀ X : Type u, S X → T X) (st : Structure S .empty) :
    map f st = empty T :=
  rfl

@[simp, grind =]
theorem map_cons {S : Type u → Type v} {T : Type u → Type w}
    (f : ∀ X : Type u, S X → T X) {X : Type u} {Xf : X → TypeTree.{u}}
    (s : S X) (sf : ∀ x : X, Structure S (Xf x)) :
    map f (cons s sf) = cons (f X s) fun x ↦ map f (sf x) :=
  rfl

@[simp, grind =]
theorem map_id {S : Type u → Type v} :
    ∀ {t : TypeTree.{u}} (st : Structure S t), map (fun _ s ↦ s) st = st
  | .empty, _ => rfl
  | .branch _ _, (s, sf) => by
    change map (fun _ s ↦ s) (cons s sf) = cons s sf
    rw [map_cons]
    refine ext_branch rfl fun x ↦ ?_
    exact map_id (sf x)

/-- Functoriality of `Structure.map` under composition of structure morphisms. -/
theorem map_comp {S : Type u → Type v} {T : Type u → Type w} {U : Type u → Type*}
    (g : ∀ X : Type u, T X → U X) (f : ∀ X : Type u, S X → T X) :
    ∀ {t : TypeTree.{u}} (st : Structure S t),
      map g (map f st) = map (fun X s ↦ g X (f X s)) st
  | .empty, _ => rfl
  | .branch _ _, (s, sf) => by
    change map g (map f (cons s sf)) = map (fun X s ↦ g X (f X s)) (cons s sf)
    rw [map_cons, map_cons, map_cons]
    refine ext_branch rfl fun x ↦ ?_
    exact map_comp g f (sf x)

/-- Induction principle on structured trees mirroring `Structure.empty` and `Structure.cons`. -/
def recOn' {S : Type u → Type v} {motive : ∀ t : TypeTree.{u}, Structure S t → Sort w}
    (hEmpty : motive .empty (empty S))
    (hBranch : ∀ {X : Type u} {Xf : X → TypeTree.{u}}
      (s : S X) (sf : ∀ x : X, Structure S (Xf x)),
      (∀ x : X, motive (Xf x) (sf x)) → motive (.branch X Xf) (cons s sf)) :
    ∀ {t : TypeTree.{u}} (st : Structure S t), motive t st
  | .empty, _ => hEmpty
  | .branch _ _, (s, sf) => hBranch s sf fun x ↦ recOn' hEmpty hBranch (sf x)

@[simp, grind =]
theorem recOn'_empty {S : Type u → Type v} {motive : ∀ t : TypeTree.{u}, Structure S t → Sort w}
    (hEmpty : motive .empty (empty S))
    (hBranch : ∀ {X : Type u} {Xf : X → TypeTree.{u}}
      (s : S X) (sf : ∀ x : X, Structure S (Xf x)),
      (∀ x : X, motive (Xf x) (sf x)) → motive (.branch X Xf) (cons s sf)) :
    recOn' hEmpty hBranch (empty S) = hEmpty :=
  rfl

@[simp, grind =]
theorem recOn'_cons {S : Type u → Type v} {motive : ∀ t : TypeTree.{u}, Structure S t → Sort w}
    (hEmpty : motive .empty (empty S))
    (hBranch : ∀ {X : Type u} {Xf : X → TypeTree.{u}}
      (s : S X) (sf : ∀ x : X, Structure S (Xf x)),
      (∀ x : X, motive (Xf x) (sf x)) → motive (.branch X Xf) (cons s sf))
    {X : Type u} {Xf : X → TypeTree.{u}} (s : S X) (sf : ∀ x : X, Structure S (Xf x)) :
    recOn' hEmpty hBranch (cons s sf) = hBranch s sf fun x ↦ recOn' hEmpty hBranch (sf x) :=
  rfl

end Structure

/-! ### Concrete two-level dependent non-vacuity witnesses -/

/-- Second-level move type for the two-level dependent witness tree: `Fin 2` after `false` and
`Fin 3` after `true`. -/
def twoLevelSecondMove : Bool → Type
  | false => Fin 2
  | true => Fin 3

/-- Unfolding lemma for `twoLevelSecondMove`. -/
theorem twoLevelSecondMove_def (b : Bool) :
    twoLevelSecondMove b = match b with | false => Fin 2 | true => Fin 3 := by
  cases b <;> rfl

/-- Reduction of `twoLevelSecondMove` on `false` to `Fin 2`. -/
@[simp, grind =]
theorem twoLevelSecondMove_false : twoLevelSecondMove false = Fin 2 :=
  rfl

/-- Reduction of `twoLevelSecondMove` on `true` to `Fin 3`. -/
@[simp, grind =]
theorem twoLevelSecondMove_true : twoLevelSecondMove true = Fin 3 :=
  rfl

/-- Concrete two-level dependent type tree with root `Bool`, branching to `Fin 2` on `false`
and `Fin 3` on `true`, with empty leaves at depth two. -/
def twoLevelTree : TypeTree.{0} :=
  TypeTree.branch Bool fun b ↦ TypeTree.branch (twoLevelSecondMove b) fun _ ↦ TypeTree.empty

/-- Unfolding lemma for `twoLevelTree`. -/
theorem twoLevelTree_def :
    twoLevelTree =
      TypeTree.branch Bool fun b ↦ TypeTree.branch (twoLevelSecondMove b) fun _ ↦ TypeTree.empty :=
  rfl

/-- Root move type of `twoLevelTree` is `Bool`. -/
@[simp, grind =]
theorem twoLevelTree_root : twoLevelTree.root = Bool :=
  rfl

/-- Child subtree of `twoLevelTree` after first move `b : Bool`. -/
@[simp, grind =]
theorem twoLevelTree_children (b : Bool) :
    twoLevelTree.children b = TypeTree.branch (twoLevelSecondMove b) fun _ ↦ TypeTree.empty :=
  rfl

/-- Genuine dependency of the second-level move type on the first move in `twoLevelTree`. -/
theorem twoLevelTree_secondMove_ne :
    (twoLevelTree.children false).root ≠ (twoLevelTree.children true).root := by
  intro h
  let e : Fin 2 ≃ Fin 3 := Equiv.cast h
  have hab : (e.symm 0).val ≠ (e.symm 1).val := fun hEq ↦
    absurd (congrArg Fin.val (e.symm.injective (Fin.ext hEq))) (by decide)
  have hac : (e.symm 0).val ≠ (e.symm 2).val := fun hEq ↦
    absurd (congrArg Fin.val (e.symm.injective (Fin.ext hEq))) (by decide)
  have hbc : (e.symm 1).val ≠ (e.symm 2).val := fun hEq ↦
    absurd (congrArg Fin.val (e.symm.injective (Fin.ext hEq))) (by decide)
  have ha : (e.symm 0).val < 2 := (e.symm 0).isLt
  have hb : (e.symm 1).val < 2 := (e.symm 1).isLt
  have hc : (e.symm 2).val < 2 := (e.symm 2).isLt
  omega

/-- Concrete path `(false, 1, <>)` in the `Fin 2` branch of `twoLevelTree`. -/
def twoLevelPathFalse : Path twoLevelTree :=
  Path.cons false (Path.cons (1 : Fin 2) Path.empty)

/-- Unfolding lemma for `twoLevelPathFalse`. -/
theorem twoLevelPathFalse_def :
    twoLevelPathFalse = Path.cons false (Path.cons (1 : Fin 2) Path.empty) :=
  rfl

/-- Concrete path `(true, 2, <>)` in the `Fin 3` branch of `twoLevelTree`. -/
def twoLevelPathTrue : Path twoLevelTree :=
  Path.cons true (Path.cons (2 : Fin 3) Path.empty)

/-- Unfolding lemma for `twoLevelPathTrue`. -/
theorem twoLevelPathTrue_def :
    twoLevelPathTrue = Path.cons true (Path.cons (2 : Fin 3) Path.empty) :=
  rfl

/-- Verification of head and tail projections on `twoLevelPathTrue`. -/
theorem twoLevelPathTrue_head_tail :
    twoLevelPathTrue.head = true ∧
      twoLevelPathTrue.tail = Path.cons (2 : Fin 3) Path.empty :=
  ⟨rfl, rfl⟩

/-- Concrete structured tree over `twoLevelTree` assigning a chosen move (`S X = X`) at every
node. -/
def twoLevelChoiceStructure : Structure (fun X ↦ X) twoLevelTree :=
  Structure.cons true fun
    | false => Structure.cons (0 : Fin 2) fun _ ↦ Structure.empty _
    | true => Structure.cons (2 : Fin 3) fun _ ↦ Structure.empty _

/-- Verification of `Structure.map` on `twoLevelChoiceStructure` along the constant family
morphism `fun _ x _ ↦ x`. -/
theorem twoLevelChoiceStructure_map_eq :
    Structure.map (T := fun X ↦ Bool → X) (fun _ x _ ↦ x) twoLevelChoiceStructure =
      Structure.cons (fun _ ↦ true) fun
        | false => Structure.cons (fun _ ↦ (0 : Fin 2)) fun _ ↦ Structure.empty _
        | true => Structure.cons (fun _ ↦ (2 : Fin 3)) fun _ ↦ Structure.empty _ := by
  refine Structure.ext_branch rfl fun b ↦ ?_
  cases b <;> rfl

end Papers.arxiv_2212_07735
