module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03194.Graphs

import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Nodup

/-!
# Generic DFS Graph Traversal and Vertex Alpha-Equivalence Algorithm

Formalizes Sections 3.1.3 and 3.1.4 of Lucas Dixon, "Basic Elements of Logical Graphs"
(`arXiv:2208.03194`, `paper.md`).

## Main definitions

- `Action`: traversal control-flow actions `Skip | Stop | Continue` (`paper.md:181`).
- `traverseDfs` and `traverseDfsPure`: early-exit DFS traversal backwards along implication edges
  (`paper.md:188-198`) and its pure non-early-exit counterpart (`paper.md:208`).
- `PartialVMap`: finite partial vertex mappings (`VMap.T`, `paper.md:216`).
- `vertexMatchPerms`: enumerates all label-preserving injective extensions matching parent lists.
- `isoTrav`, `mkGraphIsoRaw`, and `mkGraphIso`: the DFS graph-isomorphism search algorithm
  (`paper.md:222-239`), both literally (`mkGraphIsoRaw`) and with the initial root-label guard
  (`mkGraphIso`).

## Main results

- `traverseDfs_eq_traverseDfsPure`: extensional equivalence between early-exit DFS traversal and
  the pure ignore-after-stop traversal (`paper.md:208`).
- `mkGraphIsoRaw_unsound_diff_labels`: counterexample showing literal `paper.md:223` omits the
  root label equality check on mismatched singletons (logged in `README.md`
  `## Formalization Notes`).
- `mkGraphIso_sound` and `mkGraphIso_complete`: soundness and completeness of `mkGraphIso` for
  rooted assumption-graph isomorphisms `v₁ gtrdot G₁ ≃ v₂ gtrdot G₂` sending `v₁ ↦ v₂`
  (`paper.md:245`).
-/

namespace Papers.arxiv_2208_03194

public section

universe u u₁ u₂ v w

/-- Traversal control-flow actions for `traverseDfs` (`paper.md:181`). -/
public inductive Action : Type where
  /-- Skip traversing the current vertex's incoming parents. -/
  | skip : Action
  /-- Stop traversal immediately and return the updated accumulator. -/
  | stop : Action
  /-- Continue depth-first traversal over the current vertex's incoming parents. -/
  | continue : Action
  deriving DecidableEq, Repr

/-- Short-circuiting fold over a list of parent vertices: `Sum.inl a` models raising `stop_exp`
with `stopped_with := a` (`paper.md:194-198`), while `Sum.inr a` continues normally. -/
public def foldShortCircuit {β : Type u} {α : Type w} :
    (ws : List β) → (∀ u ∈ ws, α → α ⊕ α) → α → α ⊕ α
  | [], _, a => .inr a
  | u :: us, step, a =>
      match step u List.mem_cons_self a with
      | .inl aStop => .inl aStop
      | .inr a' => foldShortCircuit us (fun x hx => step x (List.mem_cons_of_mem u hx)) a'

/-- Core well-founded DFS traversal backwards along incoming edges (`paper.md:188-198`),
returning `Sum.inl a` on early `Action.stop` and `Sum.inr a` on normal completion. -/
public def traverseDfsAux {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (x : V) (hacc : Acc G.edges.Adj x) (a : α) : α ⊕ α :=
  hacc.rec (motive := fun _ _ => α → α ⊕ α)
    (fun x _ ih a =>
      match f x a with
      | (.skip, a₂) => .inr a₂
      | (.stop, a₂) => .inl a₂
      | (.continue, a₂) =>
          foldShortCircuit (parents x) (fun u hu => ih u (hp u x hu)) a₂)
    a

private theorem traverseDfsAux_intro {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (x : V) (hinv : ∀ y, G.edges.Adj y x → Acc G.edges.Adj y) (a : α) :
    traverseDfsAux f G parents hp x (.intro x hinv) a =
      match f x a with
      | (.skip, a₂) => .inr a₂
      | (.stop, a₂) => .inl a₂
      | (.continue, a₂) =>
          foldShortCircuit (parents x)
            (fun u hu => traverseDfsAux f G parents hp u (hinv u (hp u x hu))) a₂ := rfl

/-- Section 3.1.3 (`paper.md:175,188-198`): generic functional depth-first graph traversal
backwards along edges on any strict (acyclic) labelled graph. -/
public def traverseDfs {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (hG : G.IsStrict) (x : V) (a₀ : α) : α :=
  (traverseDfsAux f G parents hp x (hG.wellFounded_adj.apply x) a₀).elim id id

/-- Non-short-circuiting fold over a list of parents carrying a `stopped` flag (`paper.md:208`). -/
public def foldPure {β : Type u} {α : Type w} :
    (ws : List β) → (∀ u ∈ ws, Bool × α → Bool × α) → Bool × α → Bool × α
  | [], _, st => st
  | u :: us, step, st =>
      foldPure us (fun x hx => step x (List.mem_cons_of_mem u hx))
        (step u List.mem_cons_self st)

/-- Pure non-early-exit counterpart of `traverseDfsAux` that continues visiting remaining vertices
while ignoring them once stopped (`paper.md:208`). -/
public def traverseDfsPureAux {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (x : V) (hacc : Acc G.edges.Adj x) (st : Bool × α) : Bool × α :=
  hacc.rec (motive := fun _ _ => Bool × α → Bool × α)
    (fun x _ ih st =>
      if st.1 then st
      else match f x st.2 with
        | (.skip, a₂) => (false, a₂)
        | (.stop, a₂) => (true, a₂)
        | (.continue, a₂) =>
            foldPure (parents x) (fun u hu => ih u (hp u x hu)) (false, a₂))
    st

/-- Pure (non-early-exit) DFS traversal (`paper.md:208`). -/
public def traverseDfsPure {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (hG : G.IsStrict) (x : V) (a₀ : α) : α :=
  (traverseDfsPureAux f G parents hp x (hG.wellFounded_adj.apply x) (false, a₀)).2

private theorem traverseDfsPureAux_true {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (x : V) (hacc : Acc G.edges.Adj x) (a : α) :
    traverseDfsPureAux f G parents hp x hacc (true, a) = (true, a) := by
  cases hacc
  rfl

private theorem foldPure_true {β : Type u} {α : Type w} (ws : List β)
    (step : ∀ u ∈ ws, Bool × α → Bool × α)
    (hstep : ∀ u (hu : u ∈ ws) a, step u hu (true, a) = (true, a)) (a : α) :
    foldPure ws step (true, a) = (true, a) := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
      simp only [foldPure, hstep u List.mem_cons_self a]
      exact ih (fun x hx => step x (List.mem_cons_of_mem u hx))
        (fun x hx => hstep x (List.mem_cons_of_mem u hx))

private theorem foldShortCircuit_eq_foldPure {β : Type u} {α : Type w} (ws : List β)
    (step₁ : ∀ u ∈ ws, α → α ⊕ α)
    (step₂ : ∀ u ∈ ws, Bool × α → Bool × α)
    (htrue : ∀ u (hu : u ∈ ws) a, step₂ u hu (true, a) = (true, a))
    (hfalse : ∀ u (hu : u ∈ ws) a,
      (step₁ u hu a).elim (fun x => (true, x)) (fun x => (false, x)) = step₂ u hu (false, a))
    (a : α) :
    (foldShortCircuit ws step₁ a).elim (fun x => (true, x)) (fun x => (false, x)) =
      foldPure ws step₂ (false, a) := by
  induction ws generalizing a with
  | nil => rfl
  | cons u us ih =>
      simp only [foldShortCircuit, foldPure, ← hfalse u List.mem_cons_self a]
      cases hres : step₁ u List.mem_cons_self a with
      | inl aStop =>
          simp only [Sum.elim_inl]
          exact (foldPure_true us (fun x hx => step₂ x (List.mem_cons_of_mem u hx))
            (fun x hx => htrue x (List.mem_cons_of_mem u hx)) aStop).symm
      | inr a' =>
          simp only [Sum.elim_inr]
          exact ih (fun x hx => step₁ x (List.mem_cons_of_mem u hx))
            (fun x hx => step₂ x (List.mem_cons_of_mem u hx))
            (fun x hx => htrue x (List.mem_cons_of_mem u hx))
            (fun x hx => hfalse x (List.mem_cons_of_mem u hx)) a'

private theorem traverseDfsAux_eq_traverseDfsPureAux {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (x : V) (hacc : Acc G.edges.Adj x) (a : α) :
    (traverseDfsAux f G parents hp x hacc a).elim (fun b => (true, b)) (fun b => (false, b)) =
      traverseDfsPureAux f G parents hp x hacc (false, a) := by
  induction hacc generalizing a with
  | intro x hinv ih =>
      dsimp only [traverseDfsAux, traverseDfsPureAux]
      cases hf : f x a with
      | mk act a₂ =>
          cases act with
          | skip => rfl
          | stop => rfl
          | «continue» =>
              exact foldShortCircuit_eq_foldPure (parents x)
                (fun u hu => traverseDfsAux f G parents hp u (hinv u (hp u x hu)))
                (fun u hu => traverseDfsPureAux f G parents hp u (hinv u (hp u x hu)))
                (fun u hu b => traverseDfsPureAux_true f G parents hp u (hinv u (hp u x hu)) b)
                (fun u hu b => ih u (hp u x hu) b) a₂

/-- Section 3.1.3 (`paper.md:208`): early-exit `traverseDfs` is extensionally equal to the pure
non-early-exit function `traverseDfsPure` that continues traversal while ignoring future vertices
once stopped. -/
public theorem traverseDfs_eq_traverseDfsPure {V : Type u} {L : Type v} {α : Type w}
    (f : V → α → Action × α) (G : LabelledGraph V L)
    (parents : V → List V) (hp : ∀ u x, u ∈ parents x → G.edges.Adj u x)
    (hG : G.IsStrict) (x : V) (a₀ : α) :
    traverseDfs f G parents hp hG x a₀ = traverseDfsPure f G parents hp hG x a₀ := by
  have h := traverseDfsAux_eq_traverseDfsPureAux f G parents hp x (hG.wellFounded_adj.apply x) a₀
  have h2 := congr_arg Prod.snd h
  cases hres : traverseDfsAux f G parents hp x (hG.wellFounded_adj.apply x) a₀ with
  | inl b =>
      simp only [traverseDfs, traverseDfsPure, hres, Sum.elim_inl, id_eq] at h2 ⊢
      exact h2
  | inr b =>
      simp only [traverseDfs, traverseDfsPure, hres, Sum.elim_inr, id_eq] at h2 ⊢
      exact h2

/-! ### Section 3.1.4: Finite Partial Vertex Maps and `mkGraphIso` -/

/-- Finite partial mapping between vertices (`VMap.T`, `paper.md:216`). -/
@[ext]
public structure PartialVMap (V₁ : Type u₁) (V₂ : Type u₂) where
  /-- Partial assignment function. -/
  toFun : V₁ → Option V₂
  /-- Finite domain of assigned vertices. -/
  dom : Finset V₁
  /-- `x ∈ dom` iff `toFun x` is `some _`. -/
  mem_dom_iff : ∀ x, x ∈ dom ↔ (toFun x).isSome

namespace PartialVMap

variable {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}

/-- Two partial vertex maps are equal iff their underlying partial functions agree. -/
public theorem ext_fun {φ ψ : PartialVMap V₁ V₂} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  have hfun : φ.toFun = ψ.toFun := funext h
  have hdom : φ.dom = ψ.dom := by
    ext x
    rw [φ.mem_dom_iff, ψ.mem_dom_iff, hfun]
  exact PartialVMap.ext hfun hdom

/-- Empty partial vertex map (`VMap.empty`). -/
public def empty : PartialVMap V₁ V₂ where
  toFun := fun _ => none
  dom := ∅
  mem_dom_iff := fun _ => by simp only [Finset.notMem_empty, Option.isSome_none,
    Bool.false_eq_true]

/-- Insert or update `x ↦ y` in a partial vertex map (`VMap.add`). -/
public def insert [DecidableEq V₁] (φ : PartialVMap V₁ V₂) (x : V₁) (y : V₂) :
    PartialVMap V₁ V₂ where
  toFun := fun z => if z = x then some y else φ.toFun z
  dom := Insert.insert x φ.dom
  mem_dom_iff := fun z => by
    by_cases hz : z = x
    · simp only [Finset.mem_insert, hz, true_or, ↓reduceIte, Option.isSome_some]
    · simp only [Finset.mem_insert, hz, false_or, ↓reduceIte, φ.mem_dom_iff]

/-- Singleton partial vertex map `{v₁ ↦ v₂}` (`VMap.add v₁ v₂ VMap.empty`). -/
public def singleton [DecidableEq V₁] (v₁ : V₁) (v₂ : V₂) : PartialVMap V₁ V₂ :=
  empty.insert v₁ v₂

@[simp]
public theorem insert_apply_self [DecidableEq V₁] (φ : PartialVMap V₁ V₂) (x : V₁) (y : V₂) :
    (φ.insert x y).toFun x = some y := by
  simp only [insert, ↓reduceIte]

public theorem insert_apply_of_ne [DecidableEq V₁] (φ : PartialVMap V₁ V₂) {x z : V₁} (y : V₂)
    (h : z ≠ x) : (φ.insert x y).toFun z = φ.toFun z := by
  simp only [insert, h, ↓reduceIte]

@[simp]
public theorem insert_dom [DecidableEq V₁] (φ : PartialVMap V₁ V₂) (x : V₁) (y : V₂) :
    (φ.insert x y).dom = Insert.insert x φ.dom := by rfl

/-- Injectivity of a partial vertex map on its domain. -/
public def IsInjective (φ : PartialVMap V₁ V₂) : Prop :=
  ∀ x₁ x₂ y, φ.toFun x₁ = some y → φ.toFun x₂ = some y → x₁ = x₂

/-- Label preservation of a partial vertex map between `G₁` and `G₂`. -/
public def PreservesLabels (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (φ : PartialVMap V₁ V₂) : Prop :=
  ∀ x y, φ.toFun x = some y → G₂.label y = G₁.label x ∧ x ∈ G₁.verts ∧ y ∈ G₂.verts

/-- `ψ` extends `φ` if every binding of `φ` is preserved by `ψ`. -/
public def Extends (φ ψ : PartialVMap V₁ V₂) : Prop :=
  ∀ x y, φ.toFun x = some y → ψ.toFun x = some y

/-- Reflexivity of `Extends`. -/
public theorem Extends.refl (φ : PartialVMap V₁ V₂) : φ.Extends φ :=
  fun _ _ h => h

/-- Transitivity of `Extends`. -/
public theorem Extends.trans {φ₁ φ₂ φ₃ : PartialVMap V₁ V₂}
    (h₁ : φ₁.Extends φ₂) (h₂ : φ₂.Extends φ₃) : φ₁.Extends φ₃ :=
  fun x y h => h₂ x y (h₁ x y h)

/-- If `φ.Extends ψ`, then `φ.dom ⊆ ψ.dom`. -/
public theorem Extends.dom_subset {φ ψ : PartialVMap V₁ V₂} (h : φ.Extends ψ) :
    φ.dom ⊆ ψ.dom := by
  intro x hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((φ.mem_dom_iff x).mp hx)
  exact (ψ.mem_dom_iff x).mpr (by rw [h x y hy]; rfl)

/-- If `φ.Extends ψ` and `ψ.dom = φ.dom`, then `ψ = φ`. -/
public theorem Extends.eq_of_dom_eq {φ ψ : PartialVMap V₁ V₂}
    (hext : φ.Extends ψ) (hdom : ψ.dom = φ.dom) : ψ = φ := by
  apply ext_fun
  intro x
  cases hx : φ.toFun x with
  | some y => exact hext x y hx
  | none =>
      have hnot : x ∉ φ.dom := fun hm => by
        have := (φ.mem_dom_iff x).mp hm
        rw [hx] at this
        cases this
      rw [← hdom] at hnot
      exact Option.not_isSome_iff_eq_none.mp (mt (ψ.mem_dom_iff x).mpr hnot)

/-- Restrict a partial vertex map to a finite subset `S ⊆ ψ.dom`. -/
public def restrict [DecidableEq V₁] (ψ : PartialVMap V₁ V₂) (S : Finset V₁) :
    PartialVMap V₁ V₂ where
  toFun := fun x => if x ∈ S then ψ.toFun x else none
  dom := ψ.dom ∩ S
  mem_dom_iff := fun x => by
    by_cases hx : x ∈ S
    · simp only [Finset.mem_inter, hx, and_true, ↓reduceIte, ψ.mem_dom_iff]
    · simp only [Finset.mem_inter, hx, and_false, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true]

/-- Whether `y` already occurs in the range of `φ`. -/
public def inRange [DecidableEq V₂] (φ : PartialVMap V₁ V₂) (y : V₂) : Bool :=
  decide (∃ u ∈ φ.dom, φ.toFun u = some y)

public theorem inRange_eq_false_iff [DecidableEq V₂] {φ : PartialVMap V₁ V₂} {y : V₂} :
    φ.inRange y = false ↔ ∀ u, φ.toFun u ≠ some y := by
  simp only [inRange, decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h u hu
    exact h u ((φ.mem_dom_iff u).mpr (by rw [hu]; rfl)) hu
  · intro h u _
    exact h u

end PartialVMap

/-- Enumerate all label-preserving injective extensions of `φ` that bijectively match the parent
list `xs` in `G₁` onto the parent list `ys` in `G₂` (`vertex_match_perms`, `paper.md:234`). -/
public def vertexMatchPerms {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L) :
    List V₁ → List V₂ → PartialVMap V₁ V₂ → List (PartialVMap V₁ V₂)
  | [], ys, φ => if ys = [] then [φ] else []
  | x :: xs, ys, φ =>
      match φ.toFun x with
      | some y =>
          if y ∈ ys then
            vertexMatchPerms G₁ G₂ xs (ys.erase y) φ
          else []
      | none =>
          (ys.filter fun y =>
            !φ.inRange y && decide (G₂.label y = G₁.label x ∧ x ∈ G₁.verts ∧ y ∈ G₂.verts)).flatMap
            fun y => vertexMatchPerms G₁ G₂ xs (ys.erase y) (φ.insert x y)

/-- Exact membership specification of `vertexMatchPerms`: `ψ` is produced iff `ψ` is a
label-preserving injective extension of `φ` with domain `φ.dom ∪ xs.toFinset` mapping `xs`
bijectively onto `ys`. -/
public theorem mem_vertexMatchPerms_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L}
    {xs : List V₁} {ys : List V₂} {φ ψ : PartialVMap V₁ V₂}
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hinj : φ.IsInjective) (hlab : φ.PreservesLabels G₁ G₂) :
    ψ ∈ vertexMatchPerms G₁ G₂ xs ys φ ↔
      φ.Extends ψ ∧ ψ.IsInjective ∧ ψ.PreservesLabels G₁ G₂ ∧
      ψ.dom = φ.dom ∪ xs.toFinset ∧
      (∀ y, y ∈ ys ↔ ∃ x ∈ xs, ψ.toFun x = some y) := by
  induction xs generalizing ys φ with
  | nil =>
      simp only [vertexMatchPerms, List.toFinset_nil, Finset.union_empty, List.not_mem_nil,
        false_and, exists_false, iff_false]
      by_cases hys_empty : ys = []
      · subst hys_empty
        simp only [↓reduceIte, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          implies_true, and_true]
        constructor
        · rintro rfl
          exact ⟨PartialVMap.Extends.refl _, hinj, hlab, rfl⟩
        · rintro ⟨hext, _, _, hdom⟩
          exact hext.eq_of_dom_eq hdom
      · simp only [hys_empty, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
        intro _ _ _ _ hno
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil ys hys_empty
        exact hno y hy
  | cons x xs ih =>
      rw [List.nodup_cons] at hxs
      rcases hxs with ⟨hx_notMem, hxs_nodup⟩
      simp only [vertexMatchPerms]
      cases hφx : φ.toFun x with
      | some y =>
          have hx_dom : x ∈ φ.dom := (φ.mem_dom_iff x).mpr (by rw [hφx]; rfl)
          by_cases hy_mem : y ∈ ys
          · simp only [hy_mem, ↓reduceIte]
            rw [ih hxs_nodup (hys.erase y) hinj hlab]
            have hdom_eq : φ.dom ∪ (x :: xs).toFinset = φ.dom ∪ xs.toFinset := by
              ext z
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
              constructor
              · rintro (hz | rfl | hz)
                · exact Or.inl hz
                · exact Or.inl hx_dom
                · exact Or.inr hz
              · rintro (hz | hz)
                · exact Or.inl hz
                · exact Or.inr (Or.inr hz)
            rw [hdom_eq]
            apply and_congr_right; intro hext
            apply and_congr_right; intro hψinj
            apply and_congr_right; intro _
            apply and_congr_right; intro _
            have hψx : ψ.toFun x = some y := hext x y hφx
            constructor
            · intro hbij z
              by_cases hzy : z = y
              · subst hzy
                simp only [hy_mem, true_iff]
                exact ⟨x, List.mem_cons_self, hψx⟩
              · have herase : z ∈ ys.erase y ↔ z ∈ ys := by
                  rw [hys.mem_erase_iff]
                  exact and_iff_right hzy
                rw [← herase, hbij z]
                constructor
                · rintro ⟨a, ha, hψa⟩
                  exact ⟨a, List.mem_cons_of_mem x ha, hψa⟩
                · rintro ⟨a, ha, hψa⟩
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · rw [hψx] at hψa
                    exact False.elim (hzy (Option.some.inj hψa).symm)
                  · exact ⟨a, ha', hψa⟩
            · intro hbij z
              rw [hys.mem_erase_iff]
              constructor
              · rintro ⟨hne, hz⟩
                obtain ⟨a, ha, hψa⟩ := (hbij z).mp hz
                rcases List.mem_cons.mp ha with rfl | ha'
                · rw [hψx] at hψa
                  exact False.elim (hne (Option.some.inj hψa).symm)
                · exact ⟨a, ha', hψa⟩
              · rintro ⟨a, ha, hψa⟩
                refine ⟨?_, (hbij z).mpr ⟨a, List.mem_cons_of_mem x ha, hψa⟩⟩
                rintro rfl
                exact hx_notMem (hψinj x a z hψx hψa ▸ ha)
          · simp only [hy_mem, ↓reduceIte, List.not_mem_nil, false_iff]
            rintro ⟨hext, _, _, _, hbij⟩
            exact hy_mem ((hbij y).mpr ⟨x, List.mem_cons_self, hext x y hφx⟩)
      | none =>
          have hx_notDom : x ∉ φ.dom := fun hm => by
            have := (φ.mem_dom_iff x).mp hm
            rw [hφx] at this
            cases this
          simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, PartialVMap.inRange_eq_false_iff]
          constructor
          · rintro ⟨y, ⟨hy_ys, hy_fresh, hlab_xy, hxG₁, hyG₂⟩, hmem⟩
            have hinj' : (φ.insert x y).IsInjective := by
              intro a b z ha hb
              by_cases hax : a = x <;> by_cases hbx : b = x
              · rw [hax, hbx]
              · subst hax
                rw [PartialVMap.insert_apply_self] at ha
                rw [PartialVMap.insert_apply_of_ne _ _ hbx] at hb
                have hzy : z = y := (Option.some.inj ha).symm
                subst hzy
                exact False.elim (hy_fresh b hb)
              · subst hbx
                rw [PartialVMap.insert_apply_of_ne _ _ hax] at ha
                rw [PartialVMap.insert_apply_self] at hb
                have hzy : z = y := (Option.some.inj hb).symm
                subst hzy
                exact False.elim (hy_fresh a ha)
              · rw [PartialVMap.insert_apply_of_ne _ _ hax] at ha
                rw [PartialVMap.insert_apply_of_ne _ _ hbx] at hb
                exact hinj a b z ha hb
            have hlab' : (φ.insert x y).PreservesLabels G₁ G₂ := by
              intro a b hab
              by_cases hax : a = x
              · subst hax
                rw [PartialVMap.insert_apply_self] at hab
                have hby : b = y := (Option.some.inj hab).symm
                subst hby
                exact ⟨hlab_xy, hxG₁, hyG₂⟩
              · rw [PartialVMap.insert_apply_of_ne _ _ hax] at hab
                exact hlab a b hab
            rw [ih hxs_nodup (hys.erase y) hinj' hlab'] at hmem
            rcases hmem with ⟨hext', hψinj, hψlab, hdom', hbij'⟩
            have hψx : ψ.toFun x = some y := hext' x y (PartialVMap.insert_apply_self φ x y)
            refine ⟨fun a b hab => ?_, hψinj, hψlab, ?_, ?_⟩
            · have hax : a ≠ x := by
                rintro rfl
                rw [hφx] at hab
                cases hab
              exact hext' a b (by rwa [PartialVMap.insert_apply_of_ne _ _ hax])
            · rw [hdom', PartialVMap.insert_dom]
              ext z
              simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
              tauto
            · intro z
              by_cases hzy : z = y
              · subst hzy
                simp only [hy_ys, true_iff]
                exact ⟨x, List.mem_cons_self, hψx⟩
              · have herase : z ∈ ys.erase y ↔ z ∈ ys := by
                  rw [hys.mem_erase_iff]
                  exact and_iff_right hzy
                rw [← herase, hbij' z]
                constructor
                · rintro ⟨a, ha, hψa⟩
                  exact ⟨a, List.mem_cons_of_mem x ha, hψa⟩
                · rintro ⟨a, ha, hψa⟩
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · rw [hψx] at hψa
                    exact False.elim (hzy (Option.some.inj hψa).symm)
                  · exact ⟨a, ha', hψa⟩
          · rintro ⟨hext, hψinj, hψlab, hdom, hbij⟩
            have hx_ψdom : x ∈ ψ.dom := by
              rw [hdom]
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
            obtain ⟨y, hψx⟩ := Option.isSome_iff_exists.mp ((ψ.mem_dom_iff x).mp hx_ψdom)
            have hy_ys : y ∈ ys := (hbij y).mpr ⟨x, List.mem_cons_self, hψx⟩
            have hy_fresh : ∀ u, φ.toFun u ≠ some y := by
              intro u hu
              have hux : u = x := hψinj u x y (hext u y hu) hψx
              subst hux
              rw [hφx] at hu
              cases hu
            have hlab_xy := hψlab x y hψx
            have hinj' : (φ.insert x y).IsInjective := by
              intro a b z ha hb
              by_cases hax : a = x <;> by_cases hbx : b = x
              · rw [hax, hbx]
              · subst hax
                rw [PartialVMap.insert_apply_self] at ha
                rw [PartialVMap.insert_apply_of_ne _ _ hbx] at hb
                have hzy : z = y := (Option.some.inj ha).symm
                subst hzy
                exact False.elim (hy_fresh b hb)
              · subst hbx
                rw [PartialVMap.insert_apply_of_ne _ _ hax] at ha
                rw [PartialVMap.insert_apply_self] at hb
                have hzy : z = y := (Option.some.inj hb).symm
                subst hzy
                exact False.elim (hy_fresh a ha)
              · rw [PartialVMap.insert_apply_of_ne _ _ hax] at ha
                rw [PartialVMap.insert_apply_of_ne _ _ hbx] at hb
                exact hinj a b z ha hb
            have hlab' : (φ.insert x y).PreservesLabels G₁ G₂ := by
              intro a b hab
              by_cases hax : a = x
              · subst hax
                rw [PartialVMap.insert_apply_self] at hab
                have hby : b = y := (Option.some.inj hab).symm
                subst hby
                exact hlab_xy
              · rw [PartialVMap.insert_apply_of_ne _ _ hax] at hab
                exact hlab a b hab
            refine ⟨y, ⟨hy_ys, hy_fresh, hlab_xy⟩, ?_⟩
            rw [ih hxs_nodup (hys.erase y) hinj' hlab']
            refine ⟨?_, hψinj, hψlab, ?_, ?_⟩
            · intro a b hab
              by_cases hax : a = x
              · subst hax
                rw [PartialVMap.insert_apply_self] at hab
                exact Option.some.inj hab ▸ hψx
              · rw [PartialVMap.insert_apply_of_ne _ _ hax] at hab
                exact hext a b hab
            · rw [hdom, PartialVMap.insert_dom]
              ext z
              simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
              tauto
            · intro z
              rw [hys.mem_erase_iff]
              constructor
              · rintro ⟨hne, hz⟩
                obtain ⟨a, ha, hψa⟩ := (hbij z).mp hz
                rcases List.mem_cons.mp ha with rfl | ha'
                · rw [hψx] at hψa
                  exact False.elim (hne (Option.some.inj hψa).symm)
                · exact ⟨a, ha', hψa⟩
              · rintro ⟨a, ha, hψa⟩
                refine ⟨?_, (hbij z).mpr ⟨a, List.mem_cons_of_mem x ha, hψa⟩⟩
                rintro rfl
                exact hx_notMem (hψinj x a z hψx hψa ▸ ha)

/-- Section 3.1.4 (`paper.md:228-239`): auxiliary DFS step function `iso_trav` incrementally
extending each candidate isomorphism over the incoming assumptions of `v₁`. -/
public def isoTrav {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (parents₁ : V₁ → List V₁) (parents₂ : V₂ → List V₂)
    (v₁ : V₁) : List (PartialVMap V₁ V₂) → Action × List (PartialVMap V₁ V₂)
  | [] => (.stop, [])
  | vmaps =>
      (.continue,
        vmaps.flatMap fun φ =>
          match φ.toFun v₁ with
          | none => []
          | some v₂ => vertexMatchPerms G₁ G₂ (parents₁ v₁) (parents₂ v₂) φ)

/-- Literal `mk_graph_iso` from `paper.md:222-223`, starting DFS directly from
`[PartialVMap.singleton v₁ v₂]` without checking `l₁(v₁) = l₂(v₂)`. -/
public def mkGraphIsoRaw {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (parents₁ : V₁ → List V₁) (parents₂ : V₂ → List V₂)
    (hp₁ : ∀ u x, u ∈ parents₁ x → G₁.edges.Adj u x)
    (hG₁ : G₁.IsStrict) (v₁ : V₁) (v₂ : V₂) : List (PartialVMap V₁ V₂) :=
  traverseDfs (isoTrav G₁ G₂ parents₁ parents₂) G₁ parents₁ hp₁ hG₁ v₁
    [PartialVMap.singleton v₁ v₂]

/-- Guarded `mkGraphIso` checking root membership and root label equality `l₁(v₁) = l₂(v₂)`
before running `traverseDfs (isoTrav ...)`. -/
public def mkGraphIso {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (parents₁ : V₁ → List V₁) (parents₂ : V₂ → List V₂)
    (hp₁ : ∀ u x, u ∈ parents₁ x → G₁.edges.Adj u x)
    (hG₁ : G₁.IsStrict) (v₁ : V₁) (v₂ : V₂) : List (PartialVMap V₁ V₂) :=
  if G₂.label v₂ = G₁.label v₁ ∧ v₁ ∈ G₁.verts ∧ v₂ ∈ G₂.verts then
    traverseDfs (isoTrav G₁ G₂ parents₁ parents₂) G₁ parents₁ hp₁ hG₁ v₁
      [PartialVMap.singleton v₁ v₂]
  else []

/-- Formalization Note (Section 3.1.4, `paper.md:222-223`): without an initial root-label check,
`mkGraphIsoRaw` returns the non-label-preserving map `{0 ↦ 0}` on mismatched singletons
`singleton "a"` and `singleton "b"`. -/
public theorem mkGraphIsoRaw_unsound_diff_labels :
    ∃ (G₁ G₂ : LabelledGraph ℕ String) (hG₁ : G₁.IsStrict),
      G₁.IsStrongLogicalGraph ∧ G₂.IsStrongLogicalGraph ∧
      (0 : ℕ) ∈ G₁.verts ∧ (0 : ℕ) ∈ G₂.verts ∧ G₁.label 0 ≠ G₂.label 0 ∧
      (mkGraphIsoRaw G₁ G₂ (fun _ => []) (fun _ => []) (fun _ _ h => by cases h) hG₁ 0 0).length
        = 1 := by
  let G₁ : LabelledGraph ℕ String :=
    { verts := {0}
      label := fun n => if n = 0 then some "a" else none
      edges := ⊥
      mem_verts_iff := fun n => by
        by_cases hn : n = 0
        · simp only [Finset.mem_singleton, hn, ↓reduceIte, Option.isSome_some]
        · simp only [Finset.mem_singleton, hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      edges_mem := fun h => False.elim h }
  let G₂ : LabelledGraph ℕ String :=
    { verts := {0}
      label := fun n => if n = 0 then some "b" else none
      edges := ⊥
      mem_verts_iff := fun n => by
        by_cases hn : n = 0
        · simp only [Finset.mem_singleton, hn, ↓reduceIte, Option.isSome_some]
        · simp only [Finset.mem_singleton, hn, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      edges_mem := fun h => False.elim h }
  have h1 : G₁.IsStrongLogicalGraph := by
    rw [LabelledGraph.isStrongLogicalGraph_iff, LabelledGraph.isStrongWellFormed_iff,
      LabelledGraph.isWellFormed_iff, LabelledGraph.isInWellFormed_iff]
    refine ⟨?_, fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
    rw [LabelledGraph.isStrict_iff_acyclic]
    refine ⟨fun _ hx => ?_⟩
    cases hx with
    | single h => exact h
    | tail _ h => exact h
  have h2 : G₂.IsStrongLogicalGraph := by
    rw [LabelledGraph.isStrongLogicalGraph_iff, LabelledGraph.isStrongWellFormed_iff,
      LabelledGraph.isWellFormed_iff, LabelledGraph.isInWellFormed_iff]
    refine ⟨?_, fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
    rw [LabelledGraph.isStrict_iff_acyclic]
    refine ⟨fun _ hx => ?_⟩
    cases hx with
    | single h => exact h
    | tail _ h => exact h
  refine ⟨G₁, G₂, (LabelledGraph.isStrongLogicalGraph_iff.mp h1).1, h1, h2,
    Finset.mem_singleton_self 0, Finset.mem_singleton_self 0, by simp [G₁, G₂], ?_⟩
  have hacc : ∀ h,
      (traverseDfsAux (isoTrav G₁ G₂ (fun _ => []) (fun _ => [])) G₁ (fun _ => [])
        (fun _ _ h => by cases h) 0 h [PartialVMap.singleton 0 0]).elim id id =
      [PartialVMap.singleton 0 0] := by
    intro h
    cases h with
    | intro _ _ =>
        dsimp only [traverseDfsAux, isoTrav, PartialVMap.singleton, PartialVMap.insert,
          vertexMatchPerms, foldShortCircuit]
        simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, Sum.elim_inr,
          id_eq]
  unfold mkGraphIsoRaw traverseDfs
  rw [hacc]
  rfl

/-! ### Soundness and Completeness of `mkGraphIso` -/

/-- A partial map `ψ` matches incoming neighborhoods at `x` if `x ∈ ψ.dom` with `ψ x = some y`
and `ψ` maps `in_{G₁}(x)` onto `in_{G₂}(y)`. -/
private def MatchesParents {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (x : V₁) (ψ : PartialVMap V₁ V₂) : Prop :=
  ∃ y, ψ.toFun x = some y ∧ ∀ z, G₂.edges.Adj z y ↔ ∃ u, G₁.edges.Adj u x ∧ ψ.toFun u = some z

private theorem mem_elim_foldShortCircuit_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁]
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L}
    (ws : List V₁)
    (step : ∀ u ∈ ws, List (PartialVMap V₁ V₂) →
      List (PartialVMap V₁ V₂) ⊕ List (PartialVMap V₁ V₂))
    (S : V₁ → Finset V₁)
    (hS_closed : ∀ u ∈ ws, ∀ x ∈ S u, ∀ w, G₁.edges.Adj w x → w ∈ S u)
    (hstep_inl : ∀ u (hu : u ∈ ws) vmaps res, step u hu vmaps = .inl res → res = [])
    (hstep_spec : ∀ u (hu : u ∈ ws) vmaps,
      (∀ φ ∈ vmaps, φ.IsInjective ∧ φ.PreservesLabels G₁ G₂ ∧ u ∈ φ.dom) →
      ∀ ψ, ψ ∈ (step u hu vmaps).elim id id ↔
        ∃ φ ∈ vmaps, φ.Extends ψ ∧ ψ.IsInjective ∧ ψ.PreservesLabels G₁ G₂ ∧
          ψ.dom = φ.dom ∪ S u ∧ ∀ x ∈ S u, MatchesParents G₁ G₂ x ψ)
    (vmaps : List (PartialVMap V₁ V₂))
    (hvmaps : ∀ φ ∈ vmaps, φ.IsInjective ∧ φ.PreservesLabels G₁ G₂ ∧ ∀ u ∈ ws, u ∈ φ.dom)
    (ψ : PartialVMap V₁ V₂) :
    ψ ∈ (foldShortCircuit ws step vmaps).elim id id ↔
      ∃ φ ∈ vmaps, φ.Extends ψ ∧ ψ.IsInjective ∧ ψ.PreservesLabels G₁ G₂ ∧
        ψ.dom = φ.dom ∪ ws.foldr (fun u acc => S u ∪ acc) ∅ ∧
        ∀ u ∈ ws, ∀ x ∈ S u, MatchesParents G₁ G₂ x ψ := by
  induction ws generalizing vmaps with
  | nil =>
      simp only [foldShortCircuit, Sum.elim_inr, id_eq, List.foldr_nil, Finset.union_empty,
        List.not_mem_nil, false_implies, implies_true, and_true]
      constructor
      · intro hmem
        have hv := hvmaps ψ hmem
        exact ⟨ψ, hmem, PartialVMap.Extends.refl ψ, hv.1, hv.2.1, rfl⟩
      · rintro ⟨φ, hφ, hext, _, _, hdom⟩
        rw [hext.eq_of_dom_eq hdom]
        exact hφ
  | cons u us ih =>
      simp only [foldShortCircuit, List.foldr_cons]
      have hu_in : ∀ φ ∈ vmaps, φ.IsInjective ∧ φ.PreservesLabels G₁ G₂ ∧ u ∈ φ.dom :=
        fun φ hφ => ⟨(hvmaps φ hφ).1, (hvmaps φ hφ).2.1, (hvmaps φ hφ).2.2 u List.mem_cons_self⟩
      have mkRestrict : ∀ (φ : PartialVMap V₁ V₂),
          φ.Extends ψ → ψ.IsInjective → ψ.PreservesLabels G₁ G₂ →
          ψ.dom = φ.dom ∪ (S u ∪ us.foldr (fun u acc => S u ∪ acc) ∅) →
          (∀ x ∈ S u, MatchesParents G₁ G₂ x ψ) →
          let ψ₁ := ψ.restrict (φ.dom ∪ S u)
          φ.Extends ψ₁ ∧ ψ₁.Extends ψ ∧ ψ₁.IsInjective ∧ ψ₁.PreservesLabels G₁ G₂ ∧
            ψ₁.dom = φ.dom ∪ S u ∧ (∀ x ∈ S u, MatchesParents G₁ G₂ x ψ₁) := by
        intro φ hext hψinj hψlab hdom hmatch
        have hsub : φ.dom ∪ S u ⊆ ψ.dom := by
          rw [hdom]
          intro z hz
          simp only [Finset.mem_union] at hz ⊢
          tauto
        refine ⟨?_, ?_, ?_, ?_, Finset.inter_eq_right.mpr hsub, ?_⟩
        · intro a b hab
          have ha : a ∈ φ.dom ∪ S u :=
            Finset.mem_union_left _ ((φ.mem_dom_iff a).mpr (by rw [hab]; rfl))
          simp only [PartialVMap.restrict, ha, ↓reduceIte]
          exact hext a b hab
        · intro a b hab
          simp only [PartialVMap.restrict] at hab
          split_ifs at hab
          exact hab
        · intro a b z ha hb
          simp only [PartialVMap.restrict] at ha hb
          split_ifs at ha hb
          exact hψinj a b z ha hb
        · intro a b hab
          simp only [PartialVMap.restrict] at hab
          split_ifs at hab
          exact hψlab a b hab
        · intro x hx
          obtain ⟨y, hψx, hbij⟩ := hmatch x hx
          have hx_mem : x ∈ φ.dom ∪ S u := Finset.mem_union_right _ hx
          refine ⟨y, by simp only [PartialVMap.restrict, hx_mem, ↓reduceIte, hψx], fun z => ?_⟩
          rw [hbij z]
          constructor
          · rintro ⟨w, hwx, hψw⟩
            have hw_mem : w ∈ φ.dom ∪ S u :=
              Finset.mem_union_right _ (hS_closed u List.mem_cons_self x hx w hwx)
            exact ⟨w, hwx, by simp only [PartialVMap.restrict, hw_mem, ↓reduceIte, hψw]⟩
          · rintro ⟨w, hwx, hψw⟩
            simp only [PartialVMap.restrict] at hψw
            split_ifs at hψw
            exact ⟨w, hwx, hψw⟩
      cases hres : step u List.mem_cons_self vmaps with
      | inl aStop =>
          have hnil : aStop = [] := hstep_inl u List.mem_cons_self vmaps aStop hres
          subst hnil
          simp only [Sum.elim_inl, id_eq, List.not_mem_nil, false_iff]
          rintro ⟨φ, hφ, hext, hψinj, hψlab, hdom, hmatch⟩
          have hr := mkRestrict φ hext hψinj hψlab hdom (hmatch u List.mem_cons_self)
          have hmem : ψ.restrict (φ.dom ∪ S u) ∈ (step u List.mem_cons_self vmaps).elim id id :=
            (hstep_spec u List.mem_cons_self vmaps hu_in _).mpr
              ⟨φ, hφ, hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
          rw [hres] at hmem
          cases hmem
      | inr vmaps' =>
          have hvmaps' : ∀ φ' ∈ vmaps',
              φ'.IsInjective ∧ φ'.PreservesLabels G₁ G₂ ∧ ∀ w ∈ us, w ∈ φ'.dom := by
            intro φ' hφ'
            have hmem' : φ' ∈ (step u List.mem_cons_self vmaps).elim id id := by
              rw [hres]; exact hφ'
            obtain ⟨φ, hφ, hext, hinj', hlab', _, _⟩ :=
              (hstep_spec u List.mem_cons_self vmaps hu_in φ').mp hmem'
            exact ⟨hinj', hlab', fun w hw =>
              hext.dom_subset ((hvmaps φ hφ).2.2 w (List.mem_cons_of_mem u hw))⟩
          rw [ih (fun x hx => step x (List.mem_cons_of_mem u hx))
            (fun x hx => hS_closed x (List.mem_cons_of_mem u hx))
            (fun x hx => hstep_inl x (List.mem_cons_of_mem u hx))
            (fun x hx => hstep_spec x (List.mem_cons_of_mem u hx))
            vmaps' hvmaps']
          constructor
          · rintro ⟨φ', hφ', hext₂, hψinj, hψlab, hdom₂, hmatch₂⟩
            have hmem' : φ' ∈ (step u List.mem_cons_self vmaps).elim id id := by
              rw [hres]; exact hφ'
            obtain ⟨φ, hφ, hext₁, _, _, hdom₁, hmatch₁⟩ :=
              (hstep_spec u List.mem_cons_self vmaps hu_in φ').mp hmem'
            refine ⟨φ, hφ, hext₁.trans hext₂, hψinj, hψlab, ?_, ?_⟩
            · rw [hdom₂, hdom₁, Finset.union_assoc]
            · intro w hw x hx
              rcases List.mem_cons.mp hw with rfl | hw'
              · obtain ⟨y, hφ'x, hbij⟩ := hmatch₁ x hx
                refine ⟨y, hext₂ x y hφ'x, fun z => ?_⟩
                rw [hbij z]
                constructor
                · rintro ⟨a, hax, hφ'a⟩
                  exact ⟨a, hax, hext₂ a z hφ'a⟩
                · rintro ⟨a, hax, hψa⟩
                  have ha_dom : a ∈ φ'.dom := by
                    rw [hdom₁]
                    exact Finset.mem_union_right _ (hS_closed w List.mem_cons_self x hx a hax)
                  obtain ⟨z', hφ'a⟩ := Option.isSome_iff_exists.mp ((φ'.mem_dom_iff a).mp ha_dom)
                  have hzz' : z' = z := Option.some.inj ((hext₂ a z' hφ'a).symm.trans hψa)
                  subst hzz'
                  exact ⟨a, hax, hφ'a⟩
              · exact hmatch₂ w hw' x hx
          · rintro ⟨φ, hφ, hext, hψinj, hψlab, hdom, hmatch⟩
            have hr := mkRestrict φ hext hψinj hψlab hdom (hmatch u List.mem_cons_self)
            have hmem' : ψ.restrict (φ.dom ∪ S u) ∈ vmaps' := by
              have h := (hstep_spec u List.mem_cons_self vmaps hu_in _).mpr
                ⟨φ, hφ, hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
              rwa [hres] at h
            refine ⟨ψ.restrict (φ.dom ∪ S u), hmem', hr.2.1, hψinj, hψlab, ?_, ?_⟩
            · rw [hdom, hr.2.2.2.2.1, Finset.union_assoc]
            · intro w hw x hx
              exact hmatch w (List.mem_cons_of_mem u hw) x hx

private theorem foldShortCircuit_isoTrav_eq_inl_imp_nil {V₁ : Type u₁} {V₂ : Type u₂}
    (ws : List V₁)
    (step : ∀ u ∈ ws, List (PartialVMap V₁ V₂) →
      List (PartialVMap V₁ V₂) ⊕ List (PartialVMap V₁ V₂))
    (hstep : ∀ u (hu : u ∈ ws) vmaps res, step u hu vmaps = .inl res → res = [])
    (vmaps res : List (PartialVMap V₁ V₂))
    (h : foldShortCircuit ws step vmaps = .inl res) : res = [] := by
  induction ws generalizing vmaps with
  | nil => cases h
  | cons u us ih =>
      simp only [foldShortCircuit] at h
      cases h1 : step u List.mem_cons_self vmaps with
      | inl aStop =>
          rw [h1] at h
          have heq : aStop = res := Sum.inl.inj h
          subst heq
          exact hstep u List.mem_cons_self vmaps aStop h1
      | inr a' =>
          rw [h1] at h
          exact ih (fun x hx => step x (List.mem_cons_of_mem u hx))
            (fun x hx => hstep x (List.mem_cons_of_mem u hx)) a' h

private theorem traverseDfsAux_isoTrav_eq_inl_imp_nil {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (parents₁ : V₁ → List V₁) (parents₂ : V₂ → List V₂)
    (hp₁ : ∀ u x, u ∈ parents₁ x → G₁.edges.Adj u x)
    (v₁ : V₁) (hacc : Acc G₁.edges.Adj v₁) (vmaps res : List (PartialVMap V₁ V₂))
    (h : traverseDfsAux (isoTrav G₁ G₂ parents₁ parents₂) G₁ parents₁ hp₁ v₁ hacc vmaps =
      .inl res) :
    res = [] := by
  induction hacc generalizing vmaps res with
  | intro x hinv ih =>
      rw [traverseDfsAux_intro _ _ _ _ x hinv] at h
      cases vmaps with
      | nil =>
          dsimp only [isoTrav] at h
          exact (Sum.inl.inj h).symm
      | cons φ rest =>
          dsimp only [isoTrav] at h
          exact foldShortCircuit_isoTrav_eq_inl_imp_nil (parents₁ x)
            (fun u hu => traverseDfsAux (isoTrav G₁ G₂ parents₁ parents₂) G₁ parents₁ hp₁ u
              (hinv u (hp₁ u x hu)))
            (fun u hu vm r hr => ih u (hp₁ u x hu) vm r hr) _ res h

private theorem mem_traverseDfsAux_isoTrav_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    (G₁ : LabelledGraph V₁ L) (G₂ : LabelledGraph V₂ L)
    (parents₁ : V₁ → List V₁) (parents₂ : V₂ → List V₂)
    (hp₁_iff : ∀ u x, u ∈ parents₁ x ↔ G₁.edges.Adj u x)
    (hp₂_iff : ∀ u y, u ∈ parents₂ y ↔ G₂.edges.Adj u y)
    (hnodup₁ : ∀ x, (parents₁ x).Nodup) (hnodup₂ : ∀ y, (parents₂ y).Nodup)
    (v₁ : V₁) (hacc : Acc G₁.edges.Adj v₁) (vmaps : List (PartialVMap V₁ V₂))
    (hvmaps : ∀ φ ∈ vmaps, φ.IsInjective ∧ φ.PreservesLabels G₁ G₂ ∧ v₁ ∈ φ.dom)
    (ψ : PartialVMap V₁ V₂) :
    ψ ∈ (traverseDfsAux (isoTrav G₁ G₂ parents₁ parents₂) G₁ parents₁
      (fun u x h => (hp₁_iff u x).mp h) v₁ hacc vmaps).elim id id ↔
      ∃ φ ∈ vmaps, φ.Extends ψ ∧ ψ.IsInjective ∧ ψ.PreservesLabels G₁ G₂ ∧
        ψ.dom = φ.dom ∪ (G₁.vertexAssumptionGraph v₁).verts ∧
        ∀ x ∈ (G₁.vertexAssumptionGraph v₁).verts, MatchesParents G₁ G₂ x ψ := by
  induction hacc generalizing vmaps ψ with
  | intro v₁ hinv ih =>
      rw [traverseDfsAux_intro _ _ _ _ v₁ hinv]
      cases vmaps with
      | nil =>
          dsimp only [isoTrav, Sum.elim_inl, id_eq]
          simp only [List.not_mem_nil, false_and, exists_false]
      | cons φ₀ rest =>
          dsimp only [isoTrav]
          let vmaps1 := (φ₀ :: rest).flatMap fun φ =>
            match φ.toFun v₁ with
            | none => []
            | some v₂ => vertexMatchPerms G₁ G₂ (parents₁ v₁) (parents₂ v₂) φ
          have hvmaps1_iff : ∀ φ', φ' ∈ vmaps1 ↔
              ∃ φ ∈ φ₀ :: rest, φ.Extends φ' ∧ φ'.IsInjective ∧ φ'.PreservesLabels G₁ G₂ ∧
                φ'.dom = φ.dom ∪ (parents₁ v₁).toFinset ∧ MatchesParents G₁ G₂ v₁ φ' := by
            intro φ'
            simp only [vmaps1, List.mem_flatMap]
            constructor
            · rintro ⟨φ, hφ, hmem⟩
              have hv := hvmaps φ hφ
              obtain ⟨v₂, hφv₁⟩ := Option.isSome_iff_exists.mp ((φ.mem_dom_iff v₁).mp hv.2.2)
              rw [hφv₁] at hmem
              rw [mem_vertexMatchPerms_iff (hnodup₁ v₁) (hnodup₂ v₂) hv.1 hv.2.1] at hmem
              rcases hmem with ⟨hext, hinj', hlab', hdom', hbij'⟩
              refine ⟨φ, hφ, hext, hinj', hlab', hdom', v₂, hext v₁ v₂ hφv₁, fun z => ?_⟩
              rw [← hp₂_iff z v₂, hbij' z]
              exact exists_congr fun u => and_congr_left' (hp₁_iff u v₁)
            · rintro ⟨φ, hφ, hext, hinj', hlab', hdom', y, hφ'v₁, hbij⟩
              have hv := hvmaps φ hφ
              obtain ⟨v₂, hφv₁⟩ := Option.isSome_iff_exists.mp ((φ.mem_dom_iff v₁).mp hv.2.2)
              have hyv₂ : y = v₂ := Option.some.inj (hφ'v₁.symm.trans (hext v₁ v₂ hφv₁))
              subst hyv₂
              refine ⟨φ, hφ, ?_⟩
              rw [hφv₁, mem_vertexMatchPerms_iff (hnodup₁ v₁) (hnodup₂ y) hv.1 hv.2.1]
              refine ⟨hext, hinj', hlab', hdom', fun z => ?_⟩
              rw [hp₂_iff z y, hbij z]
              exact exists_congr fun u => and_congr_left' (hp₁_iff u v₁).symm
          have hvmaps1 : ∀ φ' ∈ vmaps1,
              φ'.IsInjective ∧ φ'.PreservesLabels G₁ G₂ ∧ ∀ u ∈ parents₁ v₁, u ∈ φ'.dom := by
            intro φ' hφ'
            obtain ⟨φ, _, _, hinj', hlab', hdom', _⟩ := (hvmaps1_iff φ').mp hφ'
            exact ⟨hinj', hlab', fun u hu => by
              rw [hdom']; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hu)⟩
          have hS_closed : ∀ u ∈ parents₁ v₁, ∀ x ∈ (G₁.vertexAssumptionGraph u).verts,
              ∀ w, G₁.edges.Adj w x → w ∈ (G₁.vertexAssumptionGraph u).verts := by
            intro u _ x hx w hwx
            rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hx ⊢
            exact ⟨(G₁.edges_mem hwx).1, .head hwx hx.2⟩
          rw [mem_elim_foldShortCircuit_iff (parents₁ v₁)
            (fun u hu => traverseDfsAux (isoTrav G₁ G₂ parents₁ parents₂) G₁ parents₁
              (fun a b h => (hp₁_iff a b).mp h) u (hinv u ((hp₁_iff u v₁).mp hu)))
            (fun u => (G₁.vertexAssumptionGraph u).verts)
            hS_closed
            (fun u hu vm r hr => traverseDfsAux_isoTrav_eq_inl_imp_nil G₁ G₂ parents₁ parents₂
              (fun a b h => (hp₁_iff a b).mp h) u (hinv u ((hp₁_iff u v₁).mp hu)) vm r hr)
            (fun u hu vm hvm ψ' => ih u ((hp₁_iff u v₁).mp hu) vm hvm ψ')
            vmaps1 hvmaps1 ψ]
          have hfold_mem : ∀ z, z ∈ (parents₁ v₁).foldr
              (fun u acc => (G₁.vertexAssumptionGraph u).verts ∪ acc) ∅ ↔
              ∃ u ∈ parents₁ v₁, z ∈ (G₁.vertexAssumptionGraph u).verts := by
            intro z
            induction parents₁ v₁ with
            | nil => simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and,
                exists_false]
            | cons a as iha =>
                simp only [List.foldr_cons, Finset.mem_union, iha, List.mem_cons, exists_eq_or_imp]
          have hdom_union : ∀ φ ∈ φ₀ :: rest,
              φ.dom ∪ (parents₁ v₁).toFinset ∪
                (parents₁ v₁).foldr (fun u acc => (G₁.vertexAssumptionGraph u).verts ∪ acc) ∅ =
              φ.dom ∪ (G₁.vertexAssumptionGraph v₁).verts := by
            intro φ hφ
            have hv := hvmaps φ hφ
            obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp ((φ.mem_dom_iff v₁).mp hv.2.2)
            have hv₁_mem : v₁ ∈ G₁.verts := (hv.2.1 v₁ y₀ hy₀).2.1
            ext z
            simp only [Finset.mem_union, List.mem_toFinset, hfold_mem,
              LabelledGraph.mem_vertexAssumptionGraph_verts]
            constructor
            · rintro ((hz | hz) | ⟨u, hu, hz, hzu⟩)
              · exact Or.inl hz
              · have hadj := (hp₁_iff z v₁).mp hz
                exact Or.inr ⟨(G₁.edges_mem hadj).1, .single hadj⟩
              · exact Or.inr ⟨hz, hzu.tail ((hp₁_iff u v₁).mp hu)⟩
            · rintro (hz | ⟨hz, hzv⟩)
              · exact Or.inl (Or.inl hz)
              · cases hzv with
                | refl => exact Or.inl (Or.inl hv.2.2)
                | @tail u _ hzu huv =>
                    exact Or.inr ⟨u, (hp₁_iff u v₁).mpr huv, hz, hzu⟩
          constructor
          · rintro ⟨φ', hφ', hext₂, hψinj, hψlab, hdom₂, hmatch₂⟩
            obtain ⟨φ, hφ, hext₁, _, _, hdom₁, hmatch₁⟩ := (hvmaps1_iff φ').mp hφ'
            refine ⟨φ, hφ, hext₁.trans hext₂, hψinj, hψlab, ?_, ?_⟩
            · rw [hdom₂, hdom₁, hdom_union φ hφ]
            · intro x hx
              rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hx
              cases hx.2 with
              | refl =>
                  obtain ⟨y, hφ'v₁, hbij⟩ := hmatch₁
                  refine ⟨y, hext₂ v₁ y hφ'v₁, fun z => ?_⟩
                  rw [hbij z]
                  constructor
                  · rintro ⟨u, huv₁, hφ'u⟩
                    exact ⟨u, huv₁, hext₂ u z hφ'u⟩
                  · rintro ⟨u, huv₁, hψu⟩
                    have hu_dom : u ∈ φ'.dom := by
                      rw [hdom₁]
                      exact Finset.mem_union_right _
                        (List.mem_toFinset.mpr ((hp₁_iff u v₁).mpr huv₁))
                    obtain ⟨z', hφ'u⟩ := Option.isSome_iff_exists.mp ((φ'.mem_dom_iff u).mp hu_dom)
                    have hzz' : z' = z := Option.some.inj ((hext₂ u z' hφ'u).symm.trans hψu)
                    subst hzz'
                    exact ⟨u, huv₁, hφ'u⟩
              | @tail u _ hxu huv₁ =>
                  exact hmatch₂ u ((hp₁_iff u v₁).mpr huv₁) x
                    (LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hx.1, hxu⟩)
          · rintro ⟨φ, hφ, hext, hψinj, hψlab, hdom, hmatch⟩
            have hv := hvmaps φ hφ
            obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp ((φ.mem_dom_iff v₁).mp hv.2.2)
            have hv₁_mem : v₁ ∈ G₁.verts := (hv.2.1 v₁ y₀ hy₀).2.1
            let φ' := ψ.restrict (φ.dom ∪ (parents₁ v₁).toFinset)
            have hsub' : φ.dom ∪ (parents₁ v₁).toFinset ⊆ ψ.dom := by
              rw [hdom]
              intro z hz
              simp only [Finset.mem_union, List.mem_toFinset,
                LabelledGraph.mem_vertexAssumptionGraph_verts] at hz ⊢
              rcases hz with hz | hz
              · exact Or.inl hz
              · have hadj := (hp₁_iff z v₁).mp hz
                exact Or.inr ⟨(G₁.edges_mem hadj).1, .single hadj⟩
            have hφ'_dom : φ'.dom = φ.dom ∪ (parents₁ v₁).toFinset :=
              Finset.inter_eq_right.mpr hsub'
            have hφ'_mem : φ' ∈ vmaps1 := by
              rw [hvmaps1_iff]
              refine ⟨φ, hφ, ?_, ?_, ?_, hφ'_dom, ?_⟩
              · intro a b hab
                have ha : a ∈ φ.dom ∪ (parents₁ v₁).toFinset :=
                  Finset.mem_union_left _ ((φ.mem_dom_iff a).mpr (by rw [hab]; rfl))
                simp only [φ', PartialVMap.restrict, ha, ↓reduceIte]
                exact hext a b hab
              · intro a b z ha hb
                simp only [φ', PartialVMap.restrict] at ha hb
                split_ifs at ha hb
                exact hψinj a b z ha hb
              · intro a b hab
                simp only [φ', PartialVMap.restrict] at hab
                split_ifs at hab
                exact hψlab a b hab
              · obtain ⟨y, hψv₁, hbij⟩ := hmatch v₁
                  (LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hv₁_mem, .refl⟩)
                have hv₁_in : v₁ ∈ φ.dom ∪ (parents₁ v₁).toFinset := Finset.mem_union_left _ hv.2.2
                refine ⟨y, by simp only [φ', PartialVMap.restrict, hv₁_in, ↓reduceIte, hψv₁],
                  fun z => ?_⟩
                rw [hbij z]
                constructor
                · rintro ⟨u, huv₁, hψu⟩
                  have hu_in : u ∈ φ.dom ∪ (parents₁ v₁).toFinset :=
                    Finset.mem_union_right _ (List.mem_toFinset.mpr ((hp₁_iff u v₁).mpr huv₁))
                  exact ⟨u, huv₁, by simp only [φ', PartialVMap.restrict, hu_in, ↓reduceIte, hψu]⟩
                · rintro ⟨u, huv₁, hφ'u⟩
                  simp only [φ', PartialVMap.restrict] at hφ'u
                  split_ifs at hφ'u
                  exact ⟨u, huv₁, hφ'u⟩
            refine ⟨φ', hφ'_mem, ?_, hψinj, hψlab, ?_, ?_⟩
            · intro a b hab
              simp only [φ', PartialVMap.restrict] at hab
              split_ifs at hab
              exact hab
            · rw [hdom, hφ'_dom, hdom_union φ hφ]
            · intro u hu x hx
              rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hx
              exact hmatch x (LabelledGraph.mem_vertexAssumptionGraph_verts.mpr
                ⟨hx.1, hx.2.tail ((hp₁_iff u v₁).mp hu)⟩)

/-- Section 3.1.4 Soundness (`paper.md:245`): every partial vertex map returned by `mkGraphIso`
induces a vertex alpha-equivalence between the rooted assumption graphs
`v₁ gtrdot G₁` and `v₂ gtrdot G₂` mapping `v₁` to `v₂`. -/
public theorem mkGraphIso_sound {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L}
    {parents₁ : V₁ → List V₁} {parents₂ : V₂ → List V₂}
    (hp₁_iff : ∀ u x, u ∈ parents₁ x ↔ G₁.edges.Adj u x)
    (hp₂_iff : ∀ u y, u ∈ parents₂ y ↔ G₂.edges.Adj u y)
    (hnodup₁ : ∀ x, (parents₁ x).Nodup) (hnodup₂ : ∀ y, (parents₂ y).Nodup)
    (hG₁ : G₁.IsStrict) {v₁ : V₁} {v₂ : V₂} {ψ : PartialVMap V₁ V₂}
    (hψ : ψ ∈ mkGraphIso G₁ G₂ parents₁ parents₂ (fun u x h => (hp₁_iff u x).mp h) hG₁ v₁ v₂) :
    ∃ e : AlphaEquiv (G₁.vertexAssumptionGraph v₁) (G₂.vertexAssumptionGraph v₂),
      ∀ x : {x // x ∈ (G₁.vertexAssumptionGraph v₁).verts},
        ψ.toFun x.val = some (e.toEquiv x).val ∧
      (x.val = v₁ → (e.toEquiv x).val = v₂) := by
  classical
  unfold mkGraphIso at hψ
  split_ifs at hψ with hguard
  · rcases hguard with ⟨hlab_root, hv₁_mem, hv₂_mem⟩
    have hvinit : ∀ φ ∈ [PartialVMap.singleton v₁ v₂],
        φ.IsInjective ∧ φ.PreservesLabels G₁ G₂ ∧ v₁ ∈ φ.dom := by
      intro φ hφ
      rw [List.mem_singleton] at hφ
      subst hφ
      refine ⟨?_, ?_, ?_⟩
      · intro a b z ha hb
        simp only [PartialVMap.singleton, PartialVMap.insert, PartialVMap.empty] at ha hb
        split_ifs at ha hb
        subst_vars
        rfl
      · intro a b hab
        simp only [PartialVMap.singleton, PartialVMap.insert, PartialVMap.empty] at hab
        split_ifs at hab with ha
        subst ha
        have hb : b = v₂ := (Option.some.inj hab).symm
        subst hb
        exact ⟨hlab_root, hv₁_mem, hv₂_mem⟩
      · simp only [PartialVMap.singleton, PartialVMap.insert_dom, Finset.mem_insert, true_or]
    unfold traverseDfs at hψ
    rw [mem_traverseDfsAux_isoTrav_iff G₁ G₂ parents₁ parents₂ hp₁_iff hp₂_iff hnodup₁ hnodup₂
      v₁ (hG₁.wellFounded_adj.apply v₁) [PartialVMap.singleton v₁ v₂] hvinit ψ] at hψ
    rcases hψ with ⟨φ, hφ, hext, hψinj, hψlab, hdom, hmatch⟩
    rw [List.mem_singleton] at hφ
    subst hφ
    have hψv₁ : ψ.toFun v₁ = some v₂ :=
      hext v₁ v₂ (PartialVMap.insert_apply_self PartialVMap.empty v₁ v₂)
    have hdom_eq : ψ.dom = (G₁.vertexAssumptionGraph v₁).verts := by
      rw [hdom]
      ext z
      simp only [Finset.mem_union, PartialVMap.singleton, PartialVMap.insert_dom,
        PartialVMap.empty, Finset.mem_insert, Finset.notMem_empty, or_false,
        LabelledGraph.mem_vertexAssumptionGraph_verts]
      constructor
      · rintro (rfl | hz)
        · exact ⟨hv₁_mem, .refl⟩
        · exact hz
      · exact Or.inr
    have hmap_mem : ∀ x ∈ (G₁.vertexAssumptionGraph v₁).verts,
        ∃ y ∈ (G₂.vertexAssumptionGraph v₂).verts, ψ.toFun x = some y := by
      intro x hx
      rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hx
      rcases hx with ⟨hxG₁, hxv₁⟩
      induction hxv₁ using Relation.ReflTransGen.head_induction_on with
      | refl =>
          exact ⟨v₂, LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hv₂_mem, .refl⟩, hψv₁⟩
      | @head a b hab hbv₁ ih =>
          obtain ⟨yb, hyb, hψb⟩ := ih (G₁.edges_mem hab).2
          have ha_dom : a ∈ ψ.dom := by
            rw [hdom_eq, LabelledGraph.mem_vertexAssumptionGraph_verts]
            exact ⟨(G₁.edges_mem hab).1, .head hab hbv₁⟩
          obtain ⟨ya, hψa⟩ := Option.isSome_iff_exists.mp ((ψ.mem_dom_iff a).mp ha_dom)
          obtain ⟨yb', hψb', hbij⟩ := hmatch b
            (LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨(G₁.edges_mem hab).2, hbv₁⟩)
          have hybeq : yb' = yb := Option.some.inj (hψb'.symm.trans hψb)
          subst hybeq
          have hadj₂ : G₂.edges.Adj ya yb' := (hbij ya).mpr ⟨a, hab, hψa⟩
          rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hyb
          exact ⟨ya, LabelledGraph.mem_vertexAssumptionGraph_verts.mpr
            ⟨(G₂.edges_mem hadj₂).1, .head hadj₂ hyb.2⟩, hψa⟩
    have hsurj : ∀ y ∈ (G₂.vertexAssumptionGraph v₂).verts,
        ∃ x ∈ (G₁.vertexAssumptionGraph v₁).verts, ψ.toFun x = some y := by
      intro y hy
      rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hy
      rcases hy with ⟨hyG₂, hyv₂⟩
      induction hyv₂ using Relation.ReflTransGen.head_induction_on with
      | refl =>
          exact ⟨v₁, LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hv₁_mem, .refl⟩, hψv₁⟩
      | @head a b hab hbv₂ ih =>
          obtain ⟨xb, hxb, hψxb⟩ := ih (G₂.edges_mem hab).2
          obtain ⟨yb', hψxb', hbij⟩ := hmatch xb hxb
          have hybeq : yb' = b := Option.some.inj (hψxb'.symm.trans hψxb)
          subst hybeq
          obtain ⟨xa, hxa_adj, hψxa⟩ := (hbij a).mp hab
          rw [LabelledGraph.mem_vertexAssumptionGraph_verts] at hxb
          exact ⟨xa, LabelledGraph.mem_vertexAssumptionGraph_verts.mpr
            ⟨(G₁.edges_mem hxa_adj).1, .head hxa_adj hxb.2⟩, hψxa⟩
    let toF : {x // x ∈ (G₁.vertexAssumptionGraph v₁).verts} →
        {y // y ∈ (G₂.vertexAssumptionGraph v₂).verts} :=
      fun x => ⟨(hmap_mem x.val x.property).choose, (hmap_mem x.val x.property).choose_spec.1⟩
    let invF : {y // y ∈ (G₂.vertexAssumptionGraph v₂).verts} →
        {x // x ∈ (G₁.vertexAssumptionGraph v₁).verts} :=
      fun y => ⟨(hsurj y.val y.property).choose, (hsurj y.val y.property).choose_spec.1⟩
    have htoF_spec : ∀ x : {x // x ∈ (G₁.vertexAssumptionGraph v₁).verts},
        ψ.toFun x.val = some (toF x).val :=
      fun x => (hmap_mem x.val x.property).choose_spec.2
    let e : AlphaEquiv (G₁.vertexAssumptionGraph v₁) (G₂.vertexAssumptionGraph v₂) :=
      { toEquiv :=
          { toFun := toF
            invFun := invF
            left_inv := fun x => by
              apply Subtype.ext
              have h1 := (hsurj (toF x).val (toF x).property).choose_spec.2
              have h2 := htoF_spec x
              exact hψinj _ _ _ h1 h2
            right_inv := fun y => by
              apply Subtype.ext
              have h1 := htoF_spec (invF y)
              have h2 := (hsurj y.val y.property).choose_spec.2
              exact Option.some.inj (h1.symm.trans h2) }
        map_label := fun x => by
          have h1 := (hψlab x.val (toF x).val (htoF_spec x)).1
          change (G₂.vertexAssumptionGraph v₂).label (toF x).val =
            (G₁.vertexAssumptionGraph v₁).label x.val
          rw [LabelledGraph.vertexAssumptionGraph_label_of_mem (toF x).property,
            LabelledGraph.vertexAssumptionGraph_label_of_mem x.property]
          exact h1
        map_adj := fun x u => by
          change (G₂.vertexAssumptionGraph v₂).edges.Adj (toF x).val (toF u).val ↔
            (G₁.vertexAssumptionGraph v₁).edges.Adj x.val u.val
          rw [LabelledGraph.vertexAssumptionGraph_adj, LabelledGraph.vertexAssumptionGraph_adj]
          simp only [x.property, u.property, (toF x).property, (toF u).property, true_and]
          obtain ⟨yu, hψu, hbij⟩ := hmatch u.val u.property
          have hyueq : yu = (toF u).val := Option.some.inj (hψu.symm.trans (htoF_spec u))
          subst hyueq
          rw [hbij (toF x).val]
          constructor
          · rintro ⟨w, hwu, hψw⟩
            have hwx : w = x.val := hψinj w x.val (toF x).val hψw (htoF_spec x)
            rwa [← hwx]
          · intro hxu
            exact ⟨x.val, hxu, htoF_spec x⟩ }
    refine ⟨e, fun x => ⟨htoF_spec x, fun hxv₁ => ?_⟩⟩
    have h1 := htoF_spec x
    rw [hxv₁, hψv₁] at h1
    exact (Option.some.inj h1).symm
  · cases hψ

/-- Section 3.1.4 Completeness (`paper.md:245`): every vertex alpha-equivalence between
`v₁ gtrdot G₁` and `v₂ gtrdot G₂` sending `v₁ ↦ v₂` is returned by `mkGraphIso`. -/
public theorem mkGraphIso_complete {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    {G₁ : LabelledGraph V₁ L} {G₂ : LabelledGraph V₂ L}
    {parents₁ : V₁ → List V₁} {parents₂ : V₂ → List V₂}
    (hp₁_iff : ∀ u x, u ∈ parents₁ x ↔ G₁.edges.Adj u x)
    (hp₂_iff : ∀ u y, u ∈ parents₂ y ↔ G₂.edges.Adj u y)
    (hnodup₁ : ∀ x, (parents₁ x).Nodup) (hnodup₂ : ∀ y, (parents₂ y).Nodup)
    (hG₁ : G₁.IsStrict) {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ G₁.verts) (hv₂ : v₂ ∈ G₂.verts)
    (e : AlphaEquiv (G₁.vertexAssumptionGraph v₁) (G₂.vertexAssumptionGraph v₂))
    (hroot : (e.toEquiv ⟨v₁, LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hv₁, .refl⟩⟩).val
      = v₂) :
    ∃ ψ ∈ mkGraphIso G₁ G₂ parents₁ parents₂ (fun u x h => (hp₁_iff u x).mp h) hG₁ v₁ v₂,
      ∀ x : {x // x ∈ (G₁.vertexAssumptionGraph v₁).verts},
        ψ.toFun x.val = some (e.toEquiv x).val := by
  classical
  have hlab_v : ∀ x : {x // x ∈ (G₁.vertexAssumptionGraph v₁).verts},
      G₂.label (e.toEquiv x).val = G₁.label x.val := by
    intro x
    have h1 := e.map_label x
    rwa [LabelledGraph.vertexAssumptionGraph_label_of_mem (e.toEquiv x).property,
      LabelledGraph.vertexAssumptionGraph_label_of_mem x.property] at h1
  have hlab_root : G₂.label v₂ = G₁.label v₁ := by
    have h1 := hlab_v ⟨v₁, LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hv₁, .refl⟩⟩
    rwa [hroot] at h1
  let S := (G₁.vertexAssumptionGraph v₁).verts
  let ψ : PartialVMap V₁ V₂ :=
    { toFun := fun x => if hx : x ∈ S then some (e.toEquiv ⟨x, hx⟩).val else none
      dom := S
      mem_dom_iff := fun x => by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceDIte, Option.isSome_some]
        · simp only [hx, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] }
  have hψ_apply : ∀ (x : {x // x ∈ S}), ψ.toFun x.val = some (e.toEquiv x).val := by
    rintro ⟨x, hx⟩
    dsimp only [ψ]
    split_ifs
    rfl
  refine ⟨ψ, ?_, hψ_apply⟩
  unfold mkGraphIso
  simp only [hlab_root, hv₁, hv₂, and_self, ↓reduceIte]
  have hvinit : ∀ φ ∈ [PartialVMap.singleton v₁ v₂],
      φ.IsInjective ∧ φ.PreservesLabels G₁ G₂ ∧ v₁ ∈ φ.dom := by
    intro φ hφ
    rw [List.mem_singleton] at hφ
    subst hφ
    refine ⟨?_, ?_, ?_⟩
    · intro a b z ha hb
      simp only [PartialVMap.singleton, PartialVMap.insert, PartialVMap.empty] at ha hb
      split_ifs at ha hb
      subst_vars
      rfl
    · intro a b hab
      simp only [PartialVMap.singleton, PartialVMap.insert, PartialVMap.empty] at hab
      split_ifs at hab with ha
      subst ha
      have hb : b = v₂ := (Option.some.inj hab).symm
      subst hb
      exact ⟨hlab_root, hv₁, hv₂⟩
    · simp only [PartialVMap.singleton, PartialVMap.insert_dom, Finset.mem_insert, true_or]
  unfold traverseDfs
  rw [mem_traverseDfsAux_isoTrav_iff G₁ G₂ parents₁ parents₂ hp₁_iff hp₂_iff hnodup₁ hnodup₂
    v₁ (hG₁.wellFounded_adj.apply v₁) [PartialVMap.singleton v₁ v₂] hvinit ψ]
  refine ⟨PartialVMap.singleton v₁ v₂, List.mem_singleton_self _, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [PartialVMap.singleton, PartialVMap.insert, PartialVMap.empty] at hab
    split_ifs at hab with ha
    have hb : b = v₂ := (Option.some.inj hab).symm
    rw [ha, hb]
    have hv₁S : v₁ ∈ S := LabelledGraph.mem_vertexAssumptionGraph_verts.mpr ⟨hv₁, .refl⟩
    rw [hψ_apply ⟨v₁, hv₁S⟩, hroot]
  · intro a b z ha hb
    simp only [ψ] at ha hb
    split_ifs at ha hb with haS hbS
    have heq : e.toEquiv ⟨a, haS⟩ = e.toEquiv ⟨b, hbS⟩ :=
      Subtype.ext (Option.some.inj (ha.trans hb.symm))
    exact congr_arg Subtype.val (e.toEquiv.injective heq)
  · intro a b hab
    simp only [ψ] at hab
    split_ifs at hab with haS
    have hb : b = (e.toEquiv ⟨a, haS⟩).val := (Option.some.inj hab).symm
    subst hb
    exact ⟨hlab_v ⟨a, haS⟩, (LabelledGraph.mem_vertexAssumptionGraph_verts.mp haS).1,
      (LabelledGraph.mem_vertexAssumptionGraph_verts.mp (e.toEquiv ⟨a, haS⟩).property).1⟩
  · ext z
    simp only [ψ, S, Finset.mem_union, PartialVMap.singleton, PartialVMap.insert_dom,
      PartialVMap.empty, Finset.mem_insert, Finset.notMem_empty, or_false,
      LabelledGraph.mem_vertexAssumptionGraph_verts]
    constructor
    · exact Or.inr
    · rintro (rfl | hz)
      · exact ⟨hv₁, .refl⟩
      · exact hz
  · intro x hx
    refine ⟨(e.toEquiv ⟨x, hx⟩).val, hψ_apply ⟨x, hx⟩, fun z => ?_⟩
    constructor
    · intro hzy
      have hy2 := LabelledGraph.mem_vertexAssumptionGraph_verts.mp (e.toEquiv ⟨x, hx⟩).property
      have hz2 : z ∈ (G₂.vertexAssumptionGraph v₂).verts :=
        LabelledGraph.mem_vertexAssumptionGraph_verts.mpr
          ⟨(G₂.edges_mem hzy).1, .head hzy hy2.2⟩
      let w := e.toEquiv.symm ⟨z, hz2⟩
      have hzw : (e.toEquiv w).val = z :=
        congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨z, hz2⟩)
      have hadj2 : (G₂.vertexAssumptionGraph v₂).edges.Adj (e.toEquiv w).val
          (e.toEquiv ⟨x, hx⟩).val := by
        rw [LabelledGraph.vertexAssumptionGraph_adj]
        refine ⟨(e.toEquiv w).property, (e.toEquiv ⟨x, hx⟩).property, ?_⟩
        rwa [hzw]
      have hadj1 := (e.map_adj w ⟨x, hx⟩).mp hadj2
      rw [LabelledGraph.vertexAssumptionGraph_adj] at hadj1
      exact ⟨w.val, hadj1.2.2, (hψ_apply w).trans (congr_arg some hzw)⟩
    · rintro ⟨u, hux, hψu⟩
      simp only [ψ] at hψu
      split_ifs at hψu with huS
      have hz : z = (e.toEquiv ⟨u, huS⟩).val := (Option.some.inj hψu).symm
      subst hz
      have hadj1 : (G₁.vertexAssumptionGraph v₁).edges.Adj u x :=
        LabelledGraph.vertexAssumptionGraph_adj.mpr ⟨huS, hx, hux⟩
      have hadj2 := (e.map_adj ⟨u, huS⟩ ⟨x, hx⟩).mpr hadj1
      exact (LabelledGraph.vertexAssumptionGraph_adj.mp hadj2).2.2

end

end Papers.arxiv_2208_03194
