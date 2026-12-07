module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gratzer, Michael Shulman, Jonathan
   Sterling, "The directed plump ordering", arXiv:2202.07329 (v2),
   https://arxiv.org/abs/2202.07329. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.W.Basic
public import PaperLib.Order.WellFounded.ListDomination
public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Logic.Equiv.Sum

/-!
# The Directed Plump Ordering on W-Types

This module formalizes Section 1 ("An ordering on W-types") of Daniel Gratzer, Michael Shulman,
and Jonathan Sterling's paper *The directed plump ordering* (`arXiv:2202.07329v2`).

Given a polynomial functor (container) `P : PFunctor.{u, v}` (`A := P.A`, `B := P.B`) whose
shapes admit binary coproducts—encoded by `sumShape : P.A → P.A → P.A` together with arity
equivalences `sumEquiv : ∀ a₁ a₂, P.B (sumShape a₁ a₂) ≃ P.B a₁ ⊕ P.B a₂` (generalizing strict
type equality `P.B (a₁ ⊕ a₂) = P.B a₁ ⊕ P.B a₂`, with constructor `CoprodClosure.ofEq`)—we define:

1. The binary join `lub` on `P.W` (`WType P.B`) and the `n`-ary non-empty join `foldLub` over
   non-empty lists `{l : List P.W // l ≠ []}` (and non-empty finite families
   `Fin (n + 1) → P.W` via `foldLubVec`).
2. The mutually inductively generated relations `PlumpLE` ($\le$) and `PlumpLT` ($\prec$) on
   `P.W`, where:
   - `PlumpLT u v` holds when there exists a non-empty finite list of branch indices
     `bs : List (P.B v.head)` (`bs ≠ []`) such that
     `u ≤ foldLub (bs.map v.children)`;
   - `PlumpLE u v` holds when for all `b : P.B u.head`, `u.children b ≺ v`.
3. Every result of Section 1:
   - Reflexivity of `PlumpLE` (`plumpLE_refl`);
   - Mutual transitivity and left/right flex (`plumpLE_trans`, `plumpLT_trans`,
     `plumpLT_of_le_of_lt`, `plumpLT_of_lt_of_le`);
   - Subrelation `PlumpLT u v → PlumpLE u v` (`plumpLE_of_lt`);
   - Universal property of finite non-empty joins for both `PlumpLE` (`foldLub_plumpLE_iff`,
     `lub_plumpLE_iff`) and `PlumpLT` (`foldLub_plumpLT_of_forall`, `lub_plumpLT`).

## Main declarations

- `Papers.arxiv_2202_07329.CoprodClosure`, `CoprodClosure.ofEq`: coproduct closure of a
  container's shapes (`sumShape` and `sumEquiv`), together with a constructor from strict type
  equality.
- `Papers.arxiv_2202_07329.lub`, `foldLub`, `foldLub_singleton`, `foldLub_cons_cons`,
  `foldLub_two`, `foldLubVec`: binary and finite non-empty joins on `P.W`.
- `Papers.arxiv_2202_07329.PlumpLE`, `PlumpLT`: the mutually inductive directed plump
  ordering relations on `P.W`.
- `Papers.arxiv_2202_07329.plumpLE_refl`, `plumpLE_trans`, `plumpLT_trans`,
  `plumpLT_of_le_of_lt`, `plumpLT_of_lt_of_le`, `plumpLE_of_lt`: preorder, transitivity, and
  flex properties.
- `Papers.arxiv_2202_07329.lub_plumpLE_iff`, `lub_plumpLT`, `foldLub_plumpLE_iff`,
  `foldLub_plumpLT_of_forall`, `foldLubVec_plumpLE_iff`, `foldLubVec_plumpLT_of_forall`:
  universal property of finite non-empty joins under `PlumpLE` and `PlumpLT`.

## Source correspondence

- `main.tex`:
  - `L109-141` (container `A ⊳ B`, extension `⟦A ⊳ B⟧`, W-type `W_{A,B}`): `PFunctor`,
    `PFunctor.Obj`, `PFunctor.W`, `PFunctor.W.mk`, `PFunctor.W.head`, `PFunctor.W.children`.
  - `L143-153` (`hatplus`, `u ⊔ v`, `⨆_{i ≤ n} u_i`): `CoprodClosure`, `lub`, `foldLub`,
    `foldLubVec`.
  - `L155-175` (inductive definition of `≤` and `≺`): `PlumpLE`, `PlumpLT`,
    `plumpLE_iff`, `plumpLT_iff`.
  -  (`main.tex:181`): `plumpLE_refl`.
  -  (`main.tex:188`): `plumpLE_trans`, `plumpLT_trans`,
    `plumpLT_of_le_of_lt`, `plumpLT_of_lt_of_le`.
  -  (`main.tex:198`): `plumpLE_of_lt`.
  -  (`main.tex:204`): `foldLub_plumpLE_iff`,
    `foldLub_plumpLT_of_forall`, `foldLubVec_plumpLE_iff`, `foldLubVec_plumpLT_of_forall`,
    `lub_plumpLE_iff`, `lub_plumpLT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_07329

universe u v

/-- Coproduct closure on the shape family of a polynomial functor `P : PFunctor.{u, v}`, given by a
binary operation `sumShape : P.A → P.A → P.A` and canonical arity equivalences
`P.B (sumShape a₁ a₂) ≃ P.B a₁ ⊕ P.B a₂`. -/
@[ext]
structure CoprodClosure (P : PFunctor.{u, v}) where
  /-- Binary coproduct on shapes. -/
  sumShape : P.A → P.A → P.A
  /-- Equivalence witnessing `P.B (sumShape a₁ a₂) ≃ P.B a₁ ⊕ P.B a₂`. -/
  sumEquiv : ∀ a₁ a₂ : P.A, P.B (sumShape a₁ a₂) ≃ P.B a₁ ⊕ P.B a₂

/-- Construct a `CoprodClosure P` from a binary shape operation satisfying strict equality
`P.B (sumShape a₁ a₂) = P.B a₁ ⊕ P.B a₂`, matching the Martin-Löf type theory formulation. -/
@[expose] def CoprodClosure.ofEq {P : PFunctor.{u, v}} (sumShape : P.A → P.A → P.A)
    (hB : ∀ a₁ a₂ : P.A, P.B (sumShape a₁ a₂) = (P.B a₁ ⊕ P.B a₂)) : CoprodClosure P where
  sumShape := sumShape
  sumEquiv a₁ a₂ := Equiv.cast (hB a₁ a₂)

/-- Definitional projection `sumShape` for `CoprodClosure.ofEq`. -/
@[simp, grind =]
theorem CoprodClosure.ofEq_sumShape {P : PFunctor.{u, v}} (sumShape : P.A → P.A → P.A)
    (hB : ∀ a₁ a₂ : P.A, P.B (sumShape a₁ a₂) = (P.B a₁ ⊕ P.B a₂)) :
    (CoprodClosure.ofEq sumShape hB).sumShape = sumShape :=
  rfl

/-- Definitional projection `sumEquiv` for `CoprodClosure.ofEq`. -/
@[simp, grind =]
theorem CoprodClosure.ofEq_sumEquiv {P : PFunctor.{u, v}} (sumShape : P.A → P.A → P.A)
    (hB : ∀ a₁ a₂ : P.A, P.B (sumShape a₁ a₂) = (P.B a₁ ⊕ P.B a₂)) (a₁ a₂ : P.A) :
    (CoprodClosure.ofEq sumShape hB).sumEquiv a₁ a₂ = Equiv.cast (hB a₁ a₂) :=
  rfl

section Operations

variable {P : PFunctor.{u, v}} (C : CoprodClosure P)

private lemma head_wmk (a : P.A) (f : P.B a → P.W) :
    (PFunctor.W.mk ⟨a, f⟩ : P.W).head = a :=
  rfl

private lemma children_wmk (a : P.A) (f : P.B a → P.W) :
    (PFunctor.W.mk ⟨a, f⟩ : P.W).children = f :=
  rfl

private lemma head_wtype_mk (a : P.A) (f : P.B a → P.W) :
    PFunctor.W.head (WType.mk a f) = a :=
  rfl

private lemma children_wtype_mk (a : P.A) (f : P.B a → P.W) :
    PFunctor.W.children (WType.mk a f) = f :=
  rfl

private lemma children_eq_of_eq {t₁ t₂ : P.W} (h : t₁ = t₂) (b : P.B t₁.head) :
    t₁.children b = t₂.children (congrArg PFunctor.W.head h ▸ b) := by
  subst h
  rfl

/-- Case split on `P.B (C.sumShape a₁ a₂)` via `C.sumEquiv a₁ a₂`. -/
@[expose] def splitChild {a₁ a₂ : P.A} {α : Sort*} (f₁ : P.B a₁ → α) (f₂ : P.B a₂ → α) :
    P.B (C.sumShape a₁ a₂) → α :=
  fun b ↦ Sum.elim f₁ f₂ (C.sumEquiv a₁ a₂ b)

/-- Explicit unfolding of `splitChild`. -/
theorem splitChild_def {a₁ a₂ : P.A} {α : Sort*} (f₁ : P.B a₁ → α) (f₂ : P.B a₂ → α)
    (b : P.B (C.sumShape a₁ a₂)) :
    splitChild C f₁ f₂ b = Sum.elim f₁ f₂ (C.sumEquiv a₁ a₂ b) :=
  rfl

/-- Left branch evaluation for `splitChild`. -/
@[simp, grind =]
theorem splitChild_symm_inl {a₁ a₂ : P.A} {α : Sort*} (f₁ : P.B a₁ → α) (f₂ : P.B a₂ → α)
    (b : P.B a₁) :
    splitChild C f₁ f₂ ((C.sumEquiv a₁ a₂).symm (Sum.inl b)) = f₁ b := by
  simp [splitChild_def]

/-- Right branch evaluation for `splitChild`. -/
@[simp, grind =]
theorem splitChild_symm_inr {a₁ a₂ : P.A} {α : Sort*} (f₁ : P.B a₁ → α) (f₂ : P.B a₂ → α)
    (b : P.B a₂) :
    splitChild C f₁ f₂ ((C.sumEquiv a₁ a₂).symm (Sum.inr b)) = f₂ b := by
  simp [splitChild_def]

/-- Binary least-upper-bound operation `u ⊔ v` on `P.W`. -/
@[expose] def lub (u v : P.W) : P.W :=
  PFunctor.W.mk ⟨C.sumShape u.head v.head, splitChild C u.children v.children⟩

/-- Unfolding characterization of `lub C`. -/
theorem lub_def (u v : P.W) :
    lub C u v =
      PFunctor.W.mk ⟨C.sumShape u.head v.head, splitChild C u.children v.children⟩ :=
  rfl

/-- Root label of `lub C u v`. -/
@[simp, grind =]
theorem head_lub (u v : P.W) : (lub C u v).head = C.sumShape u.head v.head :=
  rfl

/-- Child evaluation formula for `lub C u v`. -/
theorem child_lub_eq (u v : P.W) (b : P.B (lub C u v).head) :
    (lub C u v).children b =
      splitChild C u.children v.children (head_lub C u v ▸ b) :=
  rfl

/-- Left child projection of `lub C u v`. -/
@[simp, grind =]
theorem child_lub_inl (u v : P.W) (b : P.B u.head) :
    (lub C u v).children ((C.sumEquiv u.head v.head).symm (Sum.inl b)) = u.children b := by
  change splitChild C u.children v.children
    ((C.sumEquiv u.head v.head).symm (Sum.inl b)) = u.children b
  simp

/-- Right child projection of `lub C u v`. -/
@[simp, grind =]
theorem child_lub_inr (u v : P.W) (b : P.B v.head) :
    (lub C u v).children ((C.sumEquiv u.head v.head).symm (Sum.inr b)) = v.children b := by
  change splitChild C u.children v.children
    ((C.sumEquiv u.head v.head).symm (Sum.inr b)) = v.children b
  simp

/-- Explicit unfolding of `lub C` on `PFunctor.W.mk` constructors. -/
theorem lub_mk (a₁ : P.A) (f₁ : P.B a₁ → P.W) (a₂ : P.A) (f₂ : P.B a₂ → P.W) :
    lub C (PFunctor.W.mk ⟨a₁, f₁⟩) (PFunctor.W.mk ⟨a₂, f₂⟩) =
      PFunctor.W.mk ⟨C.sumShape a₁ a₂, splitChild C f₁ f₂⟩ :=
  rfl

/-- Iterated binary join of a non-empty list of trees `x :: xs` in `P.W`. -/
@[expose] def foldLubAux (x : P.W) : List P.W → P.W
  | [] => x
  | y :: ys => lub C x (foldLubAux y ys)

/-- Base case of `foldLubAux`. -/
@[simp, grind =]
theorem foldLubAux_nil (x : P.W) : foldLubAux C x [] = x :=
  rfl

/-- Step case of `foldLubAux`. -/
@[simp, grind =]
theorem foldLubAux_cons (x y : P.W) (ys : List P.W) :
    foldLubAux C x (y :: ys) = lub C x (foldLubAux C y ys) :=
  rfl

/-- Join of a non-empty list of trees `l : {l : List P.W // l ≠ []}` in `P.W`. -/
@[expose] def foldLub (l : {l : List P.W // l ≠ []}) : P.W :=
  match l with
  | ⟨[], h⟩ => (h rfl).elim
  | ⟨x :: xs, _⟩ => foldLubAux C x xs

/-- Unfolding characterization of `foldLub C` on `⟨x :: xs, h⟩`. -/
theorem foldLub_cons_eq (x : P.W) (xs : List P.W) (h : x :: xs ≠ []) :
    foldLub C ⟨x :: xs, h⟩ = foldLubAux C x xs :=
  rfl

/-- Definition of `foldLub C` on a singleton list. -/
@[simp, grind =]
theorem foldLub_singleton (u : P.W) :
    foldLub C ⟨[u], List.cons_ne_nil u []⟩ = u :=
  rfl

/-- Definition of `foldLub C` on a two-or-more-element list `x :: y :: ys`. -/
@[simp, grind =]
theorem foldLub_cons_cons (x y : P.W) (ys : List P.W) :
    foldLub C ⟨x :: y :: ys, List.cons_ne_nil x (y :: ys)⟩ =
      lub C x (foldLub C ⟨y :: ys, List.cons_ne_nil y ys⟩) :=
  rfl

/-- Definition of `foldLub C` on a two-element list `[u, v]`. -/
theorem foldLub_two (u v : P.W) :
    foldLub C ⟨[u, v], List.cons_ne_nil u [v]⟩ = lub C u v :=
  rfl

/-- `foldLub` over a non-empty finite family `Fin (n + 1) → P.W` matching `⨆_{i ≤ n} u_i`. -/
@[expose] def foldLubVec {n : ℕ} (f : Fin (n + 1) → P.W) : P.W :=
  foldLub C ⟨List.ofFn f, by simp⟩

/-- Unfolding characterization of `foldLubVec`. -/
theorem foldLubVec_def {n : ℕ} (f : Fin (n + 1) → P.W) :
    foldLubVec C f = foldLub C ⟨List.ofFn f, by simp⟩ :=
  rfl

end Operations

section PlumpOrder

variable {P : PFunctor.{u, v}} (C : CoprodClosure P)

private theorem map_ne_nil {α : Type*} {β : Type*} {f : α → β} {l : List α} (hl : l ≠ []) :
    l.map f ≠ [] :=
  fun h ↦ hl (List.map_eq_nil_iff.mp h)

mutual
/-- The weak directed plump ordering `u ≤ v` on `P.W`: every immediate child of `u` is
`PlumpLT`-covered by `v`. -/
inductive PlumpLE : P.W → P.W → Prop
  | intro (u v : P.W) : (∀ b : P.B u.head, PlumpLT (u.children b) v) → PlumpLE u v

/-- The strict directed plump ordering `u ≺ v` on `P.W`: there exists a non-empty finite list of
immediate branch indices of `v` whose join `PlumpLE`-dominates `u`. -/
inductive PlumpLT : P.W → P.W → Prop
  | intro (u v : P.W) (bs : List (P.B v.head)) (hbs : bs ≠ []) :
      PlumpLE u (foldLub C ⟨bs.map v.children, fun h ↦ hbs (List.map_eq_nil_iff.mp h)⟩) →
        PlumpLT u v
end

/-- Inversion characterization of `PlumpLE`. -/
theorem plumpLE_iff {u v : P.W} :
    PlumpLE C u v ↔ ∀ b : P.B u.head, PlumpLT C (u.children b) v := by
  constructor
  · intro h
    cases h with
    | intro _ _ h' => exact h'
  · exact PlumpLE.intro u v

/-- Inversion characterization of `PlumpLT`. -/
theorem plumpLT_iff {u v : P.W} :
    PlumpLT C u v ↔
      ∃ (bs : List (P.B v.head)) (hbs : bs ≠ []),
        PlumpLE C u (foldLub C ⟨bs.map v.children, fun h ↦ hbs (List.map_eq_nil_iff.mp h)⟩) := by
  constructor
  · intro h
    cases h with
    | intro _ _ bs hbs hle => exact ⟨bs, hbs, hle⟩
  · rintro ⟨bs, hbs, hle⟩
    exact PlumpLT.intro u v bs hbs hle

/-- Finite-index (`Fin (n + 1)`) characterization of `PlumpLT` matching
`∃ b₁ ... bₙ : B(v.tag), u ≤ ⨆_i v.child(bᵢ)` (`main.tex:161-166`). -/
theorem plumpLT_iff_exists_fin {u v : P.W} :
    PlumpLT C u v ↔
      ∃ (n : ℕ) (b : Fin (n + 1) → P.B v.head),
        PlumpLE C u (foldLubVec C (fun i ↦ v.children (b i))) := by
  constructor
  · intro h
    obtain ⟨bs, hbs, hle⟩ := (plumpLT_iff C).mp h
    cases hlen : bs.length with
    | zero => exact (hbs (List.eq_nil_of_length_eq_zero hlen)).elim
    | succ n =>
      let b : Fin (n + 1) → P.B v.head := fun i ↦ bs[i.cast hlen.symm]
      have hofFn : List.ofFn b = bs := by
        refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
        rw [List.getElem_ofFn]
        rfl
      have hmap : List.ofFn (fun i ↦ v.children (b i)) = bs.map v.children := by
        change List.ofFn (v.children ∘ b) = bs.map v.children
        rw [List.map_ofFn.symm, hofFn]
      refine ⟨n, b, ?_⟩
      rw [foldLubVec_def]
      have hsub : (⟨List.ofFn (fun i ↦ v.children (b i)), by simp⟩ :
          {l : List P.W // l ≠ []}) =
          ⟨bs.map v.children, fun h' ↦ hbs (List.map_eq_nil_iff.mp h')⟩ := by
        ext1; exact hmap
      rwa [hsub]
  · rintro ⟨n, b, hle⟩
    refine PlumpLT.intro u v (List.ofFn b) (by simp) ?_
    have hmap : (List.ofFn b).map v.children = List.ofFn (fun i ↦ v.children (b i)) :=
      List.map_ofFn
    have hsub : (⟨(List.ofFn b).map v.children,
        fun h' ↦ by simp at h'⟩ : {l : List P.W // l ≠ []}) =
        ⟨List.ofFn (fun i ↦ v.children (b i)), by simp⟩ := by
      ext1; exact hmap
    rw [hsub]
    simpa [foldLubVec_def] using hle

private theorem plumpLT_singleton {u v : P.W} (b : P.B v.head)
    (h : PlumpLE C u (v.children b)) : PlumpLT C u v := by
  refine PlumpLT.intro u v [b] (List.cons_ne_nil b []) ?_
  have heq : foldLub C ⟨[b].map v.children, fun h' ↦
      List.cons_ne_nil b [] (List.map_eq_nil_iff.mp h')⟩ = v.children b := by
    have hsub : (⟨[b].map v.children, fun h' ↦
        List.cons_ne_nil b [] (List.map_eq_nil_iff.mp h')⟩ : {l : List P.W // l ≠ []}) =
        ⟨[v.children b], List.cons_ne_nil _ []⟩ := by
      ext1; rfl
    rw [hsub, foldLub_singleton]
  rw [heq]
  exact h

/-- Reflexivity of `PlumpLE` by structural induction on `u : P.W`. -/
theorem plumpLE_refl (u : P.W) : PlumpLE C u u := by
  induction u with
  | mk a f ih =>
    refine PlumpLE.intro (PFunctor.W.mk ⟨a, f⟩) (PFunctor.W.mk ⟨a, f⟩) fun b ↦ ?_
    exact plumpLT_singleton C b (ih b)

/-- Every immediate child `u.children b` is `PlumpLT`-below `u`. -/
theorem plumpLT_child (u : P.W) (b : P.B u.head) : PlumpLT C (u.children b) u :=
  (plumpLE_iff C).mp (plumpLE_refl C u) b

/-- Any branch child of `lub C t₁ t₂` is either a child of `t₁` or a child of `t₂`. -/
theorem child_lub_mem {t₁ t₂ : P.W} (b : P.B (lub C t₁ t₂).head) :
    (∃ b₁ : P.B t₁.head, (lub C t₁ t₂).children b = t₁.children b₁) ∨
    (∃ b₂ : P.B t₂.head, (lub C t₁ t₂).children b = t₂.children b₂) := by
  rw [child_lub_eq C t₁ t₂ b]
  change (∃ b₁, Sum.elim t₁.children t₂.children (C.sumEquiv t₁.head t₂.head _) =
      t₁.children b₁) ∨
    (∃ b₂, Sum.elim t₁.children t₂.children (C.sumEquiv t₁.head t₂.head _) = t₂.children b₂)
  rcases C.sumEquiv t₁.head t₂.head (head_lub C t₁ t₂ ▸ b) with b₁ | b₂
  · exact Or.inl ⟨b₁, rfl⟩
  · exact Or.inr ⟨b₂, rfl⟩

/-- Every child of `foldLub C ⟨xs, hxs⟩` is a child of some element `x ∈ xs`. -/
theorem child_foldLub_exists_mem {xs : List P.W} (hxs : xs ≠ [])
    (b : P.B (foldLub C ⟨xs, hxs⟩).head) :
    ∃ x ∈ xs, ∃ bx : P.B x.head, (foldLub C ⟨xs, hxs⟩).children b = x.children bx := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons x ys ih =>
    cases ys with
    | nil =>
      have heq : foldLub C ⟨[x], hxs⟩ = x := foldLub_singleton C x
      rw [children_eq_of_eq heq b]
      exact ⟨x, List.mem_cons_self, _, rfl⟩
    | cons y zs =>
      have heq :
          foldLub C ⟨x :: y :: zs, hxs⟩ =
            lub C x (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩) :=
        foldLub_cons_cons C x y zs
      rw [children_eq_of_eq heq b]
      rcases child_lub_mem C _ with ⟨bx, hbx⟩ | ⟨byz, hbyz⟩
      · exact ⟨x, List.mem_cons_self, bx, hbx⟩
      · obtain ⟨x', hx', bx', hrec⟩ := ih (List.cons_ne_nil y zs) byz
        exact ⟨x', List.mem_cons_of_mem x hx', bx', hbyz.trans hrec⟩

private lemma isChild_children (y : P.W) (b : P.B y.head) :
    WType.IsChild (y.children b) y := by
  cases y with
  | mk a f =>
    exact (WType.isChild_mk_iff (f b) a f).mpr ⟨b, rfl⟩

/-- Every immediate child of `foldLub C ⟨xs, hxs⟩` is a `WType.IsChild` of some `x ∈ xs`. -/
theorem isChild_child_foldLub {xs : List P.W} (hxs : xs ≠ [])
    (b : P.B (foldLub C ⟨xs, hxs⟩).head) :
    ∃ x ∈ xs, WType.IsChild ((foldLub C ⟨xs, hxs⟩).children b) x := by
  obtain ⟨x, hx, bx, heq⟩ := child_foldLub_exists_mem C hxs b
  exact ⟨x, hx, by rw [heq]; exact isChild_children x bx⟩

/-- If every child of `u` and every child of `v` is `PlumpLT`-below `w`, then
`PlumpLE C (lub C u v) w`. -/
theorem plumpLE_lub_of_children {u v w : P.W}
    (hu : ∀ b : P.B u.head, PlumpLT C (u.children b) w)
    (hv : ∀ b : P.B v.head, PlumpLT C (v.children b) w) :
    PlumpLE C (lub C u v) w := by
  refine PlumpLE.intro _ _ fun b ↦ ?_
  rcases child_lub_mem C b with ⟨b₁, heq⟩ | ⟨b₂, heq⟩
  · rw [heq]; exact hu b₁
  · rw [heq]; exact hv b₂

/-- If `PlumpLE C u w` and `PlumpLE C v w`, then `PlumpLE C (lub C u v) w`. -/
theorem plumpLE_lub {u v w : P.W} (hu : PlumpLE C u w) (hv : PlumpLE C v w) :
    PlumpLE C (lub C u v) w :=
  plumpLE_lub_of_children C ((plumpLE_iff C).mp hu) ((plumpLE_iff C).mp hv)

/-- Left injection for binary join: `PlumpLE C u (lub C u v)`. -/
theorem le_lub_left (u v : P.W) : PlumpLE C u (lub C u v) := by
  refine PlumpLE.intro _ _ fun b ↦ ?_
  refine plumpLT_singleton C ((C.sumEquiv u.head v.head).symm (Sum.inl b)) ?_
  rw [child_lub_inl]
  exact plumpLE_refl C (u.children b)

/-- Right injection for binary join: `PlumpLE C v (lub C u v)`. -/
theorem le_lub_right (u v : P.W) : PlumpLE C v (lub C u v) := by
  refine PlumpLE.intro _ _ fun b ↦ ?_
  refine plumpLT_singleton C ((C.sumEquiv u.head v.head).symm (Sum.inr b)) ?_
  rw [child_lub_inr]
  exact plumpLE_refl C (v.children b)

/-- If every `x ∈ xs` satisfies `PlumpLE C x w`, then `PlumpLE C (foldLub C ⟨xs, hxs⟩) w`. -/
theorem plumpLE_foldLub_of_forall {xs : List P.W} (hxs : xs ≠ []) {w : P.W}
    (hall : ∀ x ∈ xs, PlumpLE C x w) : PlumpLE C (foldLub C ⟨xs, hxs⟩) w := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons x ys ih =>
    cases ys with
    | nil =>
      rw [foldLub_singleton]
      exact hall x List.mem_cons_self
    | cons y zs =>
      rw [foldLub_cons_cons]
      exact plumpLE_lub C (hall x List.mem_cons_self)
        (ih (List.cons_ne_nil y zs) (fun z hz ↦ hall z (List.mem_cons_of_mem x hz)))

/-- Every child of an element `u ∈ xs` appears as a child of `foldLub C ⟨xs, hxs⟩`. -/
theorem child_mem_foldLub {xs : List P.W} (hxs : xs ≠ []) {u : P.W} (hu : u ∈ xs)
    (b : P.B u.head) :
    ∃ bf : P.B (foldLub C ⟨xs, hxs⟩).head,
      (foldLub C ⟨xs, hxs⟩).children bf = u.children b := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons x ys ih =>
    cases ys with
    | nil =>
      simp only [List.mem_singleton] at hu
      subst hu
      have heq : foldLub C ⟨[u], hxs⟩ = u := foldLub_singleton C u
      exact ⟨congrArg PFunctor.W.head heq.symm ▸ b, by rw [children_eq_of_eq heq]⟩
    | cons y zs =>
      have heq :
          foldLub C ⟨x :: y :: zs, hxs⟩ =
            lub C x (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩) :=
        foldLub_cons_cons C x y zs
      rcases List.mem_cons.mp hu with rfl | hy
      · let bl := (C.sumEquiv u.head (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩).head).symm
          (Sum.inl b)
        refine ⟨congrArg PFunctor.W.head heq.symm ▸ bl, ?_⟩
        rw [children_eq_of_eq heq]
        simp [bl]
      · obtain ⟨bf', hbf'⟩ := ih (List.cons_ne_nil y zs) hy
        let br := (C.sumEquiv x.head (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩).head).symm
          (Sum.inr bf')
        refine ⟨congrArg PFunctor.W.head heq.symm ▸ br, ?_⟩
        rw [children_eq_of_eq heq]
        have hstep :
            (lub C x (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩)).children br =
              (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩).children bf' :=
          child_lub_inr C x (foldLub C ⟨y :: zs, List.cons_ne_nil y zs⟩) bf'
        simpa [br] using hstep.trans hbf'

/-- Direct membership injection `u ∈ xs → PlumpLE C u (foldLub C ⟨xs, hxs⟩)`. -/
theorem le_foldLub_of_mem {xs : List P.W} (hxs : xs ≠ []) {u : P.W} (hu : u ∈ xs) :
    PlumpLE C u (foldLub C ⟨xs, hxs⟩) := by
  refine PlumpLE.intro _ _ fun b ↦ ?_
  obtain ⟨bf, hbf⟩ := child_mem_foldLub C hxs hu b
  refine plumpLT_singleton C bf ?_
  rw [hbf]
  exact plumpLE_refl C (u.children b)

/-- Direct subset monotonicity for `foldLub`: if `xs ⊆ ys`, then
`PlumpLE C (foldLub C ⟨xs, hxs⟩) (foldLub C ⟨ys, hys⟩)`. -/
theorem foldLub_le_foldLub_of_subset {xs ys : List P.W} (hxs : xs ≠ []) (hys : ys ≠ [])
    (hsub : xs ⊆ ys) : PlumpLE C (foldLub C ⟨xs, hxs⟩) (foldLub C ⟨ys, hys⟩) :=
  plumpLE_foldLub_of_forall C hxs fun _ hx ↦ le_foldLub_of_mem C hys (hsub hx)

private theorem plumpLT_mono_children {z t₁ t₂ : P.W} (hz : PlumpLT C z t₁)
    (hsub : ∀ b₁ : P.B t₁.head, ∃ b₂ : P.B t₂.head, t₂.children b₂ = t₁.children b₁) :
    PlumpLT C z t₂ := by
  classical
  obtain ⟨bs, hbs, hle⟩ := (plumpLT_iff C).mp hz
  let φ : P.B t₁.head → P.B t₂.head := fun b₁ ↦ (hsub b₁).choose
  have hφ : ∀ b₁, t₂.children (φ b₁) = t₁.children b₁ := fun b₁ ↦ (hsub b₁).choose_spec
  have hmap : (bs.map φ).map t₂.children = bs.map t₁.children := by
    rw [List.map_map]
    exact List.map_congr_left fun b₁ _ ↦ hφ b₁
  refine PlumpLT.intro z t₂ (bs.map φ) (map_ne_nil hbs) ?_
  have hfold_eq :
      foldLub C ⟨(bs.map φ).map t₂.children, map_ne_nil (map_ne_nil hbs)⟩ =
        foldLub C ⟨bs.map t₁.children, map_ne_nil hbs⟩ := by
    congr 1
    exact Subtype.ext hmap
  rw [hfold_eq]
  exact hle

private theorem plumpLE_mono_children {x t₁ t₂ : P.W} (hx : PlumpLE C x t₁)
    (hsub : ∀ b₁ : P.B t₁.head, ∃ b₂ : P.B t₂.head, t₂.children b₂ = t₁.children b₁) :
    PlumpLE C x t₂ :=
  PlumpLE.intro x t₂ fun b ↦ plumpLT_mono_children C ((plumpLE_iff C).mp hx b) hsub

private theorem foldLub_children_subset {xs ys : List P.W} (hxs : xs ≠ []) (hys : ys ≠ [])
    (hsub : xs ⊆ ys) (b₁ : P.B (foldLub C ⟨xs, hxs⟩).head) :
    ∃ b₂ : P.B (foldLub C ⟨ys, hys⟩).head,
      (foldLub C ⟨ys, hys⟩).children b₂ = (foldLub C ⟨xs, hxs⟩).children b₁ := by
  obtain ⟨x, hx, bx, hbx⟩ := child_foldLub_exists_mem C hxs b₁
  obtain ⟨b₂, hb₂⟩ := child_mem_foldLub C hys (hsub hx) bx
  exact ⟨b₂, hb₂.trans hbx.symm⟩

private theorem plump_foldLub_trans_aux :
    ∀ xs : List P.W, ∀ hxs : xs ≠ [],
      (∀ u w : P.W,
        PlumpLE C u (foldLub C ⟨xs, hxs⟩) → (∀ x ∈ xs, PlumpLE C x w) → PlumpLE C u w) ∧
      (∀ u w : P.W,
        PlumpLE C u (foldLub C ⟨xs, hxs⟩) → (∀ x ∈ xs, PlumpLT C x w) → PlumpLT C u w) := by
  intro xs
  have hwf : WellFounded (fun u v : List P.W ↦ List.DomLT WType.IsChild u v) :=
    List.wellFounded_domLT WType.wellFounded_isChild
  refine hwf.induction (C := fun xs ↦ ∀ hxs : xs ≠ [],
    (∀ u w : P.W,
      PlumpLE C u (foldLub C ⟨xs, hxs⟩) → (∀ x ∈ xs, PlumpLE C x w) → PlumpLE C u w) ∧
    (∀ u w : P.W,
      PlumpLE C u (foldLub C ⟨xs, hxs⟩) → (∀ x ∈ xs, PlumpLT C x w) → PlumpLT C u w)) xs ?_
  intro xs ih hxs
  have ha :
      ∀ u w : P.W,
        PlumpLE C u (foldLub C ⟨xs, hxs⟩) → (∀ x ∈ xs, PlumpLE C x w) → PlumpLE C u w := by
    intro u w hu hxw
    refine PlumpLE.intro u w fun b ↦ ?_
    have hlt : PlumpLT C (u.children b) (foldLub C ⟨xs, hxs⟩) := (plumpLE_iff C).mp hu b
    obtain ⟨bs, hbs, hle_bs⟩ := (plumpLT_iff C).mp hlt
    let ys := bs.map (foldLub C ⟨xs, hxs⟩).children
    have hys : ys ≠ [] := map_ne_nil hbs
    have hdom : List.DomLT WType.IsChild ys xs := by
      refine (List.domLT_def WType.IsChild ys xs).mpr ⟨hxs, fun y hy ↦ ?_⟩
      obtain ⟨bf, _, rfl⟩ := List.mem_map.mp hy
      exact isChild_child_foldLub C hxs bf
    have hys_lt : ∀ y ∈ ys, PlumpLT C y w := by
      intro y hy
      obtain ⟨bf, _, rfl⟩ := List.mem_map.mp hy
      obtain ⟨x, hx, bx, heq⟩ := child_foldLub_exists_mem C hxs bf
      rw [heq]
      exact (plumpLE_iff C).mp (hxw x hx) bx
    exact (ih ys hdom hys).2 (u.children b) w hle_bs hys_lt
  refine ⟨ha, ?_⟩
  intro u w hu hxw
  classical
  have hchoice :
      ∀ x : P.W, ∃ cs : List (P.B w.head),
        x ∈ xs → ∃ hcs : cs ≠ [],
          PlumpLE C x (foldLub C ⟨cs.map w.children, map_ne_nil hcs⟩) := by
    intro x
    by_cases hx : x ∈ xs
    · obtain ⟨cs, hcs, hle⟩ := (plumpLT_iff C).mp (hxw x hx)
      exact ⟨cs, fun _ ↦ ⟨hcs, hle⟩⟩
    · exact ⟨[], fun h ↦ (hx h).elim⟩
  let csFun : P.W → List (P.B w.head) := fun x ↦ (hchoice x).choose
  let csAll : List (P.B w.head) := xs.flatMap csFun
  have hcsAll : csAll ≠ [] := by
    cases xs with
    | nil => exact (hxs rfl).elim
    | cons x₀ xs' =>
      have hx₀_ne : csFun x₀ ≠ [] := ((hchoice x₀).choose_spec List.mem_cons_self).1
      intro hnil
      simp only [csAll, List.flatMap_cons, List.append_eq_nil_iff] at hnil
      exact hx₀_ne hnil.1
  let W' := foldLub C ⟨csAll.map w.children, map_ne_nil hcsAll⟩
  have hxW' : ∀ x ∈ xs, PlumpLE C x W' := by
    intro x hx
    obtain ⟨hcs_x, hle_x⟩ := (hchoice x).choose_spec hx
    have hsub_cs : csFun x ⊆ csAll := by
      intro c hc
      exact List.mem_flatMap.mpr ⟨x, hx, hc⟩
    have hsub_map : (csFun x).map w.children ⊆ csAll.map w.children :=
      List.map_subset w.children hsub_cs
    have hchildren := foldLub_children_subset C (map_ne_nil hcs_x)
      (map_ne_nil hcsAll) hsub_map
    exact plumpLE_mono_children C hle_x hchildren
  have huW' : PlumpLE C u W' := ha u W' hu hxW'
  exact PlumpLT.intro u w csAll hcsAll huW'

/-- Transitivity of `PlumpLE`: if `u ≤ v` and `v ≤ w`, then `u ≤ w`. -/
theorem plumpLE_trans {u v w : P.W} (huv : PlumpLE C u v) (hvw : PlumpLE C v w) :
    PlumpLE C u w := by
  have h := (plump_foldLub_trans_aux C [v] (List.cons_ne_nil v [])).1 u w
  rw [foldLub_singleton] at h
  exact h huv (by simpa using hvw)

/-- Right flex property: if `u ≺ v` and `v ≤ w`, then `u ≺ w`. -/
theorem plumpLT_of_lt_of_le {u v w : P.W} (huv : PlumpLT C u v) (hvw : PlumpLE C v w) :
    PlumpLT C u w := by
  obtain ⟨bs, hbs, hle⟩ := (plumpLT_iff C).mp huv
  have h := (plump_foldLub_trans_aux C (bs.map v.children) (map_ne_nil hbs)).2 u w hle
  refine h fun x hx ↦ ?_
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact (plumpLE_iff C).mp hvw b

/-- Left flex property: if `u ≤ v` and `v ≺ w`, then `u ≺ w`. -/
theorem plumpLT_of_le_of_lt {u v w : P.W} (huv : PlumpLE C u v) (hvw : PlumpLT C v w) :
    PlumpLT C u w := by
  obtain ⟨bs, hbs, hle⟩ := (plumpLT_iff C).mp hvw
  exact PlumpLT.intro u w bs hbs (plumpLE_trans C huv hle)

/-- Every immediate child of `u` satisfies `PlumpLE C (u.children b) u`. -/
theorem plumpLE_child (u : P.W) (b : P.B u.head) : PlumpLE C (u.children b) u := by
  induction u with
  | mk a f ih =>
    refine PlumpLE.intro (f b) (WType.mk a f) fun b' ↦ ?_
    exact plumpLT_of_le_of_lt C (ih b b') (plumpLT_child C (WType.mk a f) b)

/-- Monotonicity of `PlumpLT`: `u ≺ v` implies `u ≤ v`. -/
theorem plumpLE_of_lt {u v : P.W} (huv : PlumpLT C u v) : PlumpLE C u v := by
  refine PlumpLE.intro u v fun b ↦ ?_
  exact plumpLT_of_le_of_lt C (plumpLE_child C u b) huv

/-- Transitivity of `PlumpLT`: if `u ≺ v` and `v ≺ w`, then `u ≺ w`. -/
theorem plumpLT_trans {u v w : P.W} (huv : PlumpLT C u v) (hvw : PlumpLT C v w) :
    PlumpLT C u w :=
  plumpLT_of_le_of_lt C (plumpLE_of_lt C huv) hvw

/-- Universal property of finite non-empty joins under `PlumpLE`: `foldLub C ⟨xs, hxs⟩ ≤ v` if
and only if `x ≤ v` for all `x ∈ xs`. -/
theorem foldLub_plumpLE_iff {xs : List P.W} (hxs : xs ≠ []) {v : P.W} :
    PlumpLE C (foldLub C ⟨xs, hxs⟩) v ↔ ∀ x ∈ xs, PlumpLE C x v := by
  constructor
  · intro h x hx
    exact plumpLE_trans C (le_foldLub_of_mem C hxs hx) h
  · exact plumpLE_foldLub_of_forall C hxs

/-- Finite non-empty join preservation under `PlumpLT`: if `x ≺ v` for all `x ∈ xs`, then
`foldLub C ⟨xs, hxs⟩ ≺ v`. -/
theorem foldLub_plumpLT_of_forall {xs : List P.W} (hxs : xs ≠ []) {v : P.W}
    (h : ∀ x ∈ xs, PlumpLT C x v) : PlumpLT C (foldLub C ⟨xs, hxs⟩) v :=
  (plump_foldLub_trans_aux C xs hxs).2 (foldLub C ⟨xs, hxs⟩) v (plumpLE_refl C _) h

/-- Universal property of finite non-empty joins under `PlumpLT`: `foldLub C ⟨xs, hxs⟩ ≺ v` if
and only if `x ≺ v` for all `x ∈ xs`. -/
theorem foldLub_plumpLT_iff {xs : List P.W} (hxs : xs ≠ []) {v : P.W} :
    PlumpLT C (foldLub C ⟨xs, hxs⟩) v ↔ ∀ x ∈ xs, PlumpLT C x v :=
  ⟨fun h _ hx ↦ plumpLT_of_le_of_lt C (le_foldLub_of_mem C hxs hx) h,
   foldLub_plumpLT_of_forall C hxs⟩

/-- Universal property of `Fin (n + 1)`-indexed non-empty joins under `PlumpLE`. -/
theorem foldLubVec_plumpLE_iff {n : ℕ} (f : Fin (n + 1) → P.W) {v : P.W} :
    PlumpLE C (foldLubVec C f) v ↔ ∀ i : Fin (n + 1), PlumpLE C (f i) v := by
  rw [foldLubVec_def, foldLub_plumpLE_iff]
  constructor
  · intro h i
    exact h (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i

/-- `Fin (n + 1)`-indexed non-empty join preservation under `PlumpLT`. -/
theorem foldLubVec_plumpLT_of_forall {n : ℕ} (f : Fin (n + 1) → P.W) {v : P.W}
    (h : ∀ i : Fin (n + 1), PlumpLT C (f i) v) : PlumpLT C (foldLubVec C f) v := by
  refine foldLub_plumpLT_of_forall C (xs := List.ofFn f) (by simp) fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

/-- Universal property of `Fin (n + 1)`-indexed non-empty joins under `PlumpLT`. -/
theorem foldLubVec_plumpLT_iff {n : ℕ} (f : Fin (n + 1) → P.W) {v : P.W} :
    PlumpLT C (foldLubVec C f) v ↔ ∀ i : Fin (n + 1), PlumpLT C (f i) v :=
  ⟨fun h i ↦ plumpLT_of_le_of_lt C
    ((foldLubVec_plumpLE_iff C f).mp (plumpLE_refl C (foldLubVec C f)) i) h,
   foldLubVec_plumpLT_of_forall C f⟩

/-- Universal property of binary joins under `PlumpLE`: `u ⊔ v ≤ w ↔ u ≤ w ∧ v ≤ w`. -/
theorem lub_plumpLE_iff {u v w : P.W} :
    PlumpLE C (lub C u v) w ↔ PlumpLE C u w ∧ PlumpLE C v w :=
  ⟨fun h ↦ ⟨plumpLE_trans C (le_lub_left C u v) h, plumpLE_trans C (le_lub_right C u v) h⟩,
   fun ⟨hu, hv⟩ ↦ plumpLE_lub C hu hv⟩

/-- Binary join preservation under `PlumpLT`: if `u ≺ w` and `v ≺ w`, then `u ⊔ v ≺ w`. -/
theorem lub_plumpLT {u v w : P.W} (hu : PlumpLT C u w) (hv : PlumpLT C v w) :
    PlumpLT C (lub C u v) w := by
  have h := foldLub_plumpLT_of_forall C (xs := [u, v]) (List.cons_ne_nil u [v]) (v := w)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
  simpa [foldLub_two] using h

/-- Universal property of binary joins under `PlumpLT`: `u ⊔ v ≺ w ↔ u ≺ w ∧ v ≺ w`. -/
theorem lub_plumpLT_iff {u v w : P.W} :
    PlumpLT C (lub C u v) w ↔ PlumpLT C u w ∧ PlumpLT C v w :=
  ⟨fun h ↦ ⟨plumpLT_of_le_of_lt C (le_lub_left C u v) h,
     plumpLT_of_le_of_lt C (le_lub_right C u v) h⟩,
   fun ⟨hu, hv⟩ ↦ lub_plumpLT C hu hv⟩

end PlumpOrder

end Papers.arxiv_2202_07329
