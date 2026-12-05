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

public import PaperLib.ModelTheory.ManySorted.Algebra.Initial
public import Papers.arxiv_2204_12133.Rewriting
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.List.Perm.Basic

/-!
# Concrete Preordered Algebra Examples and Semi-Invariants

Formalization of the concrete model-theoretic examples and semi-invariants from Sections 3.1 and
3.2.1 of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction*
(`arXiv:2204.12133v1`), under standard Lean axioms:

1. A two-constant preordered algebra signature where the unique `POA` homomorphism from the
   discrete two-element model to the linearly ordered two-element model is bijective yet admits no
   inverse `POA` homomorphism (`twoConstHom_unique`, `twoConstIdHom_bijective`,
   `isEmpty_poaIso_twoConst`).
2. The `BUBBLE-SORT` specification (`bubbleSortSig`, `bubbleAppendAssoc`, `bubbleSortRule`) over
   the standard list algebra `bubbleSortMS`, together with its total model `bubbleTotalPOA`,
   ordered adjacent-swap model `bubbleSwapPOA`, and permutation-restricted inversion model
   `bubblePermInvPOA` (plus the concatenation counterexample `not_append_monotone_listInversions`
   for unrestricted inversion comparison).
3. The inversion-extended signature `bubbleSortInvSig`, strict inversion decrease and well-founded
   termination of adjacent bubble-sort steps (`bubbleSwapStep_inversions`,
   `wellFounded_bubbleSwapStep`), non-increasing Horn satisfaction (`bubbleNonIncrHorn_holdsIn`),
   distinct-state strict decrease (`bubbleDistinctStrictDecrSent_realize`), and refutation of the
   reflexive strict Horn clause (`not_bubbleStrictDecrHorn_holdsIn`).

## Main declarations

- `Papers.arxiv_2204_12133.twoConstSig`, `Papers.arxiv_2204_12133.twoConstDiscPOA`,
  `Papers.arxiv_2204_12133.twoConstOrdPOA`, `Papers.arxiv_2204_12133.twoConstHom_unique`,
  `Papers.arxiv_2204_12133.twoConstIdHom_bijective`,
  `Papers.arxiv_2204_12133.isEmpty_poaIso_twoConst`
- `Papers.arxiv_2204_12133.bubbleSortSig`, `Papers.arxiv_2204_12133.bubbleSortRule`,
  `Papers.arxiv_2204_12133.bubbleSortMS`, `Papers.arxiv_2204_12133.bubbleTotalPOA`,
  `Papers.arxiv_2204_12133.BubbleSwapStep`, `Papers.arxiv_2204_12133.bubbleSwapPOA`,
  `Papers.arxiv_2204_12133.listInversions`, `Papers.arxiv_2204_12133.bubblePermInvPOA`,
  `Papers.arxiv_2204_12133.not_append_monotone_listInversions`,
  `Papers.arxiv_2204_12133.not_bubbleSortRule_holdsIn_bubblePermInvPOA`
- `Papers.arxiv_2204_12133.wellFounded_bubbleSwapStep`,
  `Papers.arxiv_2204_12133.bubbleSortInvSig`, `Papers.arxiv_2204_12133.bubbleSwapInvPOA`,
  `Papers.arxiv_2204_12133.bubbleNonIncrHorn_holdsIn`,
  `Papers.arxiv_2204_12133.bubbleDistinctStrictDecrSent_realize`,
  `Papers.arxiv_2204_12133.not_bubbleStrictDecrHorn_holdsIn`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Sections 3.1 & 3.2.1:
  - Section 3.1, Example (bijective non-isomorphism, lines 925–934): `twoConstSig`,
    `twoConstDiscPOA`, `twoConstOrdPOA`, `twoConstHom_unique`, `twoConstIdHom_bijective`,
    `isEmpty_poaHom_ord_to_disc`, `isEmpty_poaIso_twoConst`.
  - Section 3.1, Example (, lines 952–1090): `bubbleSortSig`,
    `bubbleAppendAssoc`, `bubbleSortRule`, `bubbleSortMS`, `bubbleAppendAssoc_holdsIn`,
    `bubbleTotalPOA`, `BubbleSwapStep`, `bubbleSwapPOA`, `listInversions`, `bubblePermInvPOA`,
    `bubbleSortRule_holdsIn_bubbleTotalPOA`, `bubbleSortRule_holdsIn_bubbleSwapPOA`,
    `not_append_monotone_listInversions`, `not_bubbleSortRule_holdsIn_bubblePermInvPOA`.
  - Section 3.2.1, Example (termination semi-invariant, lines 1253–1261):
    `bubbleSwapStep_inversions`, `wellFounded_bubbleSwapStep`, `bubbleSortInvSig`,
    `bubbleSwapInvPOA`, `bubbleNonIncrHorn_holdsIn`, `bubbleDistinctStrictDecrSent_realize`,
    `not_bubbleStrictDecrHorn_holdsIn`.

## Formalization Notes

See `README.md#formalization-notes` (and `FreeExamples.lean`) for the compiling
counterexamples and repairs in Example  item 3
(`not_append_monotone_listInversions`, `bubblePermInvPOA`) and Section 3.2.1
(`not_bubbleStrictDecrHorn_holdsIn`, `bubbleNonIncrHorn_holdsIn`,
`bubbleDistinctStrictDecrSent_realize`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂

/-- Embeds an open `MSA` term over `sig` and variables `X` as a ground term over
`sig.addConstants X`. -/
def closeTerm {sig : MSASignature.{0}} {X : sig.Sorts → Type} {s : sig.Sorts}
    (t : MSTerm sig X s) : GroundTerm (sig.addConstants X) s :=
  MSTerm.equivGroundAddConstants sig X s t

@[simp] lemma eval_closeTerm {sig : MSASignature.{0}} (A : MSAlgebra.{0, v} sig)
    {X : sig.Sorts → Type} (θ : ∀ s, X s → A.carrier s) {s : sig.Sorts}
    (t : MSTerm sig X s) :
    (A.expandConstants θ).eval (closeTerm t) = A.evalTerm θ t :=
  A.expandConstants_eval_equivGroundAddConstants θ t

@[simp] lemma symm_closeTerm {sig : MSASignature.{0}} {X : sig.Sorts → Type} {s : sig.Sorts}
    (t : MSTerm sig X s) :
    (MSTerm.equivGroundAddConstants sig X s).symm (closeTerm t) = t :=
  (MSTerm.equivGroundAddConstants sig X s).symm_apply_apply t

/-- Embeds an open term over `sig.toMS` and variables `X` as a ground term over
`(sig.addConstants X).toMS`. -/
def closePOATerm {sig : POASignature.{0}}
    {X : sig.DataSorts ⊕ sig.SysSorts → Type} {u : sig.DataSorts ⊕ sig.SysSorts}
    (t : MSTerm sig.toMS X u) : GroundTerm (sig.addConstants X).toMS u :=
  MSTerm.equivGroundAddConstants sig.toMS X u t

@[simp] lemma eval_closePOATerm {sig : POASignature.{0}} (A : MSAlgebra.{0, v} sig.toMS)
    {X : sig.DataSorts ⊕ sig.SysSorts → Type} (θ : ∀ u, X u → A.carrier u)
    {u : sig.DataSorts ⊕ sig.SysSorts} (t : MSTerm sig.toMS X u) :
    (A.expandConstants θ).eval (closePOATerm t) = A.evalTerm θ t :=
  A.expandConstants_eval_equivGroundAddConstants θ t

lemma eval_expandConstants_closePOATerm {sig : POASignature.{0}} (P : POAlgebra.{0, v} sig)
    {X : sig.DataSorts ⊕ sig.SysSorts → Type} (θ : ∀ u, X u → P.toMS.carrier u)
    {u : sig.DataSorts ⊕ sig.SysSorts} (t : MSTerm sig.toMS X u) :
    (P.expandConstants θ).toMS.eval (closePOATerm t) = P.toMS.evalTerm θ t :=
  P.toMS.expandConstants_eval_equivGroundAddConstants θ t

/-- Constructs a `Preorder` directly from a reflexive, transitive relation `r` without inheriting
any ambient `LT` instance on `α`. -/
@[reducible] def preorderOfRel {α : Type v} (r : α → α → Prop) (hrefl : ∀ x, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z) : Preorder α where
  le := r
  lt x y := r x y ∧ ¬ r y x
  le_refl := hrefl
  le_trans := htrans
  lt_iff_le_not_ge _ _ := Iff.rfl

lemma pointwiseRel_change_sig {D S : Type}
    {op₁ op₂ : List (D ⊕ S) → D ⊕ S → Type}
    {carrier : D ⊕ S → Type} {le : ∀ s : S, Preorder (carrier (.inr s))} :
    ∀ {w : List (D ⊕ S)} {xs ys : ArgList carrier w},
      PointwiseRel ⟨D, S, op₁⟩ carrier le xs ys →
      PointwiseRel ⟨D, S, op₂⟩ carrier le xs ys
  | [], .nil, .nil, .nil => .nil
  | .inl _ :: _, .cons _ _, .cons _ _, .cons h hs => .cons h (pointwiseRel_change_sig hs)
  | .inr _ :: _, .cons _ _, .cons _ _, .cons h hs => .cons h (pointwiseRel_change_sig hs)

/-! ### 1. Bijective `POA` Homomorphism Whose Inverse Is Not Monotone -/

/-- Two-constant operation family `a, b` on a single system sort with no data sorts. -/
inductive TwoConstOp : List (PEmpty ⊕ Unit) → PEmpty ⊕ Unit → Type where
  /-- First system constant `a`. -/
  | a : TwoConstOp [] (.inr ())
  /-- Second system constant `b`. -/
  | b : TwoConstOp [] (.inr ())

/-- Single-system-sort `POA` signature equipped with two constants `a` and `b`. -/
@[reducible] def twoConstSig : POASignature.{0} := ⟨PEmpty, Unit, TwoConstOp⟩

/-- Sort-indexed carrier family `PEmpty` (data) and `Bool` (system) for `twoConstSig`. -/
abbrev TwoConstCarrier : PEmpty ⊕ Unit → Type
  | .inl e => PEmpty.elim e
  | .inr _ => Bool

/-- Two-element `MSAlgebra` over `twoConstSig.toMS` interpreting `a ↦ false` and `b ↦ true`. -/
@[reducible] def twoConstMS : MSAlgebra.{0, 0} twoConstSig.toMS where
  carrier := TwoConstCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .a, .nil => false
    | _, _, .b, .nil => true

/-- Discrete two-element `POA` algebra over `twoConstSig` whose system preorder is equality. -/
@[reducible] def twoConstDiscPOA : POAlgebra.{0, 0} twoConstSig where
  toMS := twoConstMS
  le _ :=
    { le := Eq
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
      lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩ }
  monotone' fn xs ys _ := by cases fn <;> cases xs <;> cases ys <;> rfl

/-- Ordered two-element `POA` algebra over `twoConstSig` with `false ≤ true`. -/
@[reducible] def twoConstOrdPOA : POAlgebra.{0, 0} twoConstSig where
  toMS := twoConstMS
  le _ := (inferInstance : Preorder Bool)
  monotone' fn xs ys _ := by cases fn <;> cases xs <;> cases ys <;> exact le_rfl

/-- Canonical `POA` homomorphism from `twoConstDiscPOA` to `twoConstOrdPOA`. -/
def twoConstIdHom : POAHom twoConstDiscPOA twoConstOrdPOA where
  toMS := MSHom.id twoConstMS
  monotone' _ _ _ h := by subst h; exact le_rfl

/-- There is a unique `POA` homomorphism from `twoConstDiscPOA` to `twoConstOrdPOA`. -/
theorem twoConstHom_unique : Nonempty (Unique (POAHom twoConstDiscPOA twoConstOrdPOA)) := by
  refine ⟨{ default := twoConstIdHom, uniq := fun h ↦ ?_ }⟩
  ext u x
  rcases u with e | ⟨⟩
  · exact PEmpty.elim e
  · cases x
    · exact h.toMS.map_op TwoConstOp.a .nil
    · exact h.toMS.map_op TwoConstOp.b .nil

/-- The unique `POA` homomorphism `twoConstIdHom` is bijective on every sort. -/
theorem twoConstIdHom_bijective (u : twoConstSig.DataSorts ⊕ twoConstSig.SysSorts) :
    Function.Bijective (twoConstIdHom u) := by
  rcases u with e | ⟨⟩
  · exact PEmpty.elim e
  · exact Function.bijective_id

/-- No `POA` homomorphism exists from `twoConstOrdPOA` back to `twoConstDiscPOA`. -/
theorem isEmpty_poaHom_ord_to_disc : IsEmpty (POAHom twoConstOrdPOA twoConstDiscPOA) := by
  refine ⟨fun g ↦ ?_⟩
  have ha : g (.inr ()) false = false := g.toMS.map_op TwoConstOp.a .nil
  have hb : g (.inr ()) true = true := g.toMS.map_op TwoConstOp.b .nil
  have hle : (twoConstOrdPOA.le ()).le false true := Bool.false_le true
  have hmon : g (.inr ()) false = g (.inr ()) true := g.monotone () hle
  rw [ha, hb] at hmon
  exact Bool.false_ne_true hmon

/-- Despite admitting a sortwise bijective `POA` homomorphism, `twoConstDiscPOA` and
`twoConstOrdPOA` are not isomorphic as `POA` algebras. -/
theorem isEmpty_poaIso_twoConst : IsEmpty (POAIso twoConstDiscPOA twoConstOrdPOA) :=
  ⟨fun e ↦ isEmpty_poaHom_ord_to_disc.false e.inv⟩

/-! ### 2. `BUBBLE-SORT` Specification and Its Preordered Models -/

/-- Data sorts of `BUBBLE-SORT`: natural numbers and Booleans. -/
inductive BubbleDataSort : Type where
  /-- Sort of natural numbers. -/
  | nat : BubbleDataSort
  /-- Sort of Booleans. -/
  | bool : BubbleDataSort

/-- Operation symbols of `BUBBLE-SORT` over data sorts `{nat, bool}` and system sort `list`. -/
inductive BubbleSortOp : List (BubbleDataSort ⊕ Unit) → BubbleDataSort ⊕ Unit → Type where
  /-- Boolean constant `true`. -/
  | btrue : BubbleSortOp [] (.inl .bool)
  /-- Boolean constant `false`. -/
  | bfalse : BubbleSortOp [] (.inl .bool)
  /-- Strict order test `lt : nat × nat → bool`. -/
  | lt : BubbleSortOp [.inl .nat, .inl .nat] (.inl .bool)
  /-- Singleton list constructor `elem : nat → list`. -/
  | elem : BubbleSortOp [.inl .nat] (.inr ())
  /-- Empty list constant `nil : list`. -/
  | nil : BubbleSortOp [] (.inr ())
  /-- List concatenation `append : list × list → list`. -/
  | append : BubbleSortOp [.inr (), .inr ()] (.inr ())

/-- Preordered algebraic signature of `BUBBLE-SORT`. -/
@[reducible] def bubbleSortSig : POASignature.{0} := ⟨BubbleDataSort, Unit, BubbleSortOp⟩

/-- Sort-indexed carrier family `(ℕ, Bool, List ℕ)` for `BUBBLE-SORT` algebras. -/
abbrev BubbleCarrier : BubbleDataSort ⊕ Unit → Type
  | .inl .nat => ℕ
  | .inl .bool => Bool
  | .inr _ => List ℕ

/-- Variable index type `{m, n}` for binary natural-number rules. -/
inductive TwoNatVar : Type where
  /-- First variable `m`. -/
  | m : TwoNatVar
  /-- Second variable `n`. -/
  | n : TwoNatVar

/-- Sort-indexed variable family with three system-sort list variables. -/
abbrev ThreeListVars : BubbleDataSort ⊕ Unit → Type
  | .inl _ => PEmpty
  | .inr _ => Fin 3

/-- Sort-indexed variable family with two `nat` variables `m, n`. -/
abbrev TwoNatVars : BubbleDataSort ⊕ Unit → Type
  | .inl .nat => TwoNatVar
  | .inl .bool => PEmpty
  | .inr _ => PEmpty

/-- Sort-indexed variable family with a single `nat` variable. -/
abbrev OneNatVars : BubbleDataSort ⊕ Unit → Type
  | .inl .nat => Unit
  | .inl .bool => PEmpty
  | .inr _ => PEmpty

/-- Sort-indexed variable family with a single system-sort list variable. -/
abbrev OneListVars : BubbleDataSort ⊕ Unit → Type
  | .inl _ => PEmpty
  | .inr _ => Unit

/-- Associativity equation `(l₀ ++ l₁) ++ l₂ = l₀ ++ (l₁ ++ l₂)` over `bubbleSortSig`. -/
@[reducible] def bubbleAppendAssoc : CondEq bubbleSortSig.toMS where
  vars := ThreeListVars
  premises := []
  sort := .inr ()
  lhs := closeTerm (sig := bubbleSortSig.toMS) (X := ThreeListVars)
    (.app BubbleSortOp.append
      (.cons (.app BubbleSortOp.append (.cons (.var 0) (.cons (.var 1) .nil)))
        (.cons (.var 2) .nil)))
  rhs := closeTerm (sig := bubbleSortSig.toMS) (X := ThreeListVars)
    (.app BubbleSortOp.append
      (.cons (.var 0)
        (.cons (.app BubbleSortOp.append (.cons (.var 1) (.cons (.var 2) .nil))) .nil)))

/-- Conditional transition `crl m n => n m if n < m` of `BUBBLE-SORT`. -/
@[reducible] def bubbleSortRule : CondTrans bubbleSortSig where
  vars := TwoNatVars
  premises :=
    [ .inl
        { sort := .inl .bool
          lhs := closePOATerm (sig := bubbleSortSig) (X := TwoNatVars)
            (.app BubbleSortOp.lt (.cons (.var TwoNatVar.n) (.cons (.var TwoNatVar.m) .nil)))
          rhs := closePOATerm (sig := bubbleSortSig) (X := TwoNatVars)
            (.app BubbleSortOp.btrue .nil) } ]
  sort := ()
  lhs := closePOATerm (sig := bubbleSortSig) (X := TwoNatVars)
    (.app BubbleSortOp.append
      (.cons (.app BubbleSortOp.elem (.cons (.var TwoNatVar.m) .nil))
        (.cons (.app BubbleSortOp.elem (.cons (.var TwoNatVar.n) .nil)) .nil)))
  rhs := closePOATerm (sig := bubbleSortSig) (X := TwoNatVars)
    (.app BubbleSortOp.append
      (.cons (.app BubbleSortOp.elem (.cons (.var TwoNatVar.n) .nil))
        (.cons (.app BubbleSortOp.elem (.cons (.var TwoNatVar.m) .nil)) .nil)))

/-- Standard underlying many-sorted algebra `(ℕ, Bool, List ℕ)` of `BUBBLE-SORT`. -/
@[reducible] def bubbleSortMS : MSAlgebra.{0, 0} bubbleSortSig.toMS where
  carrier := BubbleCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .btrue, .nil => true
    | _, _, .bfalse, .nil => false
    | _, _, .lt, .cons x (.cons y .nil) => decide (x < y)
    | _, _, .elem, .cons x .nil => [x]
    | _, _, .nil, .nil => []
    | _, _, .append, .cons l₁ (.cons l₂ .nil) => l₁ ++ l₂

/-- List concatenation associativity holds in `bubbleSortMS`. -/
theorem bubbleAppendAssoc_holdsIn : bubbleAppendAssoc.HoldsIn bubbleSortMS := by
  intro θ _
  rw [eval_closeTerm, eval_closeTerm]
  simp [List.append_assoc]

/-- First `BUBBLE-SORT` preordered model: total preorder `l ≤ l'` for all `l, l' : List ℕ`. -/
@[reducible] def bubbleTotalPOA : POAlgebra.{0, 0} bubbleSortSig where
  toMS := bubbleSortMS
  le _ :=
    { le := fun _ _ ↦ True
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ trivial
      le_trans := fun _ _ _ _ _ ↦ trivial
      lt_iff_le_not_ge := fun _ _ ↦ by simp }
  monotone' _ _ _ _ := trivial

/-- `bubbleTotalPOA` satisfies `bubbleSortRule`. -/
theorem bubbleSortRule_holdsIn_bubbleTotalPOA : bubbleSortRule.HoldsIn bubbleTotalPOA := by
  intro _ _ _
  trivial

/-- Single adjacent out-of-order swap `l₁ ++ [m, n] ++ l₂ ⇒ l₁ ++ [n, m] ++ l₂` with `n < m`. -/
inductive BubbleSwapStep : List ℕ → List ℕ → Prop where
  /-- Swaps adjacent elements `m` and `n` whenever `n < m`. -/
  | swap (l₁ l₂ : List ℕ) {m n : ℕ} (h : n < m) :
      BubbleSwapStep (l₁ ++ [m, n] ++ l₂) (l₁ ++ [n, m] ++ l₂)

private lemma bubbleSwapStep_append_left (p : List ℕ) {l l' : List ℕ} (h : BubbleSwapStep l l') :
    BubbleSwapStep (p ++ l) (p ++ l') := by
  cases h with
  | swap l₁ l₂ hnm =>
      simpa only [List.append_assoc] using BubbleSwapStep.swap (p ++ l₁) l₂ hnm

private lemma bubbleSwapStep_append_right (q : List ℕ) {l l' : List ℕ} (h : BubbleSwapStep l l') :
    BubbleSwapStep (l ++ q) (l' ++ q) := by
  cases h with
  | swap l₁ l₂ hnm =>
      simpa only [List.append_assoc] using BubbleSwapStep.swap l₁ (l₂ ++ q) hnm

lemma reflTransGen_bubbleSwapStep_append {l₁ l₁' l₂ l₂' : List ℕ}
    (h₁ : Relation.ReflTransGen BubbleSwapStep l₁ l₁')
    (h₂ : Relation.ReflTransGen BubbleSwapStep l₂ l₂') :
    Relation.ReflTransGen BubbleSwapStep (l₁ ++ l₂) (l₁' ++ l₂') := by
  have leftStep : Relation.ReflTransGen BubbleSwapStep (l₁ ++ l₂) (l₁' ++ l₂) := by
    induction h₁ with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (bubbleSwapStep_append_right l₂ hs)
  have rightStep : Relation.ReflTransGen BubbleSwapStep (l₁' ++ l₂) (l₁' ++ l₂') := by
    induction h₂ with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (bubbleSwapStep_append_left l₁' hs)
  exact leftStep.trans rightStep

/-- Second `BUBBLE-SORT` preordered model: reflexive-transitive closure of ordered adjacent
swaps `BubbleSwapStep`. -/
@[reducible] def bubbleSwapPOA : POAlgebra.{0, 0} bubbleSortSig where
  toMS := bubbleSortMS
  le _ := preorderOfRel (Relation.ReflTransGen BubbleSwapStep)
    (fun _ ↦ .refl) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  monotone' {w s} fn xs ys hrel := by
    match w, s, fn, xs, ys, hrel with
    | _, _, .elem, .cons _ .nil, .cons _ .nil, .cons hxy .nil =>
        change _ = _ at hxy; subst hxy; exact .refl
    | _, _, .nil, .nil, .nil, .nil => exact .refl
    | _, _, .append, .cons _ (.cons _ .nil), .cons _ (.cons _ .nil), .cons h₁ (.cons h₂ .nil) =>
        exact reflTransGen_bubbleSwapStep_append h₁ h₂

/-- `bubbleSwapPOA` satisfies `bubbleSortRule`. -/
theorem bubbleSortRule_holdsIn_bubbleSwapPOA : bubbleSortRule.HoldsIn bubbleSwapPOA := by
  intro θ heq _
  have hp := heq _ (List.mem_singleton.mpr rfl)
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at hp
  have hlt : θ (.inl .nat) TwoNatVar.n < θ (.inl .nat) TwoNatVar.m :=
    of_decide_eq_true hp
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
  exact Relation.ReflTransGen.single (BubbleSwapStep.swap [] [] hlt)

/-- Number of inversions `|(i, j) : i < j ∧ l[j] < l[i]|` in a list of natural numbers. -/
def listInversions : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + listInversions xs

/-- Number of cross-inversions `(x, y) ∈ l₁ × l₂` with `y < x`. -/
def crossInversions : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | x :: xs, l₂ => (l₂.filter (· < x)).length + crossInversions xs l₂

/-- Raw inversion comparison `listInversions l ≤ listInversions l'` fails monotonicity under list
concatenation (`[2, 2]` and `[0, 3]` both have `0` inversions, whereas `[2, 2, 1]` has `2`
inversions and `[0, 3, 1]` has `1`). -/
theorem not_append_monotone_listInversions :
    listInversions [2, 2] ≤ listInversions [0, 3] ∧
      listInversions [1] ≤ listInversions [1] ∧
      ¬ (listInversions ([2, 2] ++ [1]) ≤ listInversions ([0, 3] ++ [1])) := by
  decide

lemma listInversions_append (l₁ l₂ : List ℕ) :
    listInversions (l₁ ++ l₂) =
      listInversions l₁ + listInversions l₂ + crossInversions l₁ l₂ := by
  induction l₁ with
  | nil => simp [listInversions, crossInversions]
  | cons x xs ih =>
      simp only [List.cons_append, listInversions, crossInversions, List.filter_append,
        List.length_append, ih]
      omega

private lemma perm_length_filter (p : ℕ → Bool) {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    (l₁.filter p).length = (l₂.filter p).length := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases hp : p x <;> simp [hp, ih]
  | swap x y l => cases hx : p x <;> cases hy : p y <;> simp [hx, hy]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma crossInversions_perm_right (l₁ : List ℕ) {l₂ l₂' : List ℕ} (h : l₂.Perm l₂') :
    crossInversions l₁ l₂ = crossInversions l₁ l₂' := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
      simp only [crossInversions, perm_length_filter (· < x) h, ih]

lemma crossInversions_perm_left {l₁ l₁' : List ℕ} (h : l₁.Perm l₁') (l₂ : List ℕ) :
    crossInversions l₁ l₂ = crossInversions l₁' l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [crossInversions, ih]
  | swap x y l => simp only [crossInversions]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Third `BUBBLE-SORT` preordered model (repaired so concatenation is monotone): permutation
equivalence together with non-decreasing inversion count `l.Perm l' ∧ inv(l) ≤ inv(l')`. -/
@[reducible] def bubblePermInvPOA : POAlgebra.{0, 0} bubbleSortSig where
  toMS := bubbleSortMS
  le _ := preorderOfRel (fun l l' ↦ l.Perm l' ∧ listInversions l ≤ listInversions l')
    (fun l ↦ ⟨List.Perm.refl l, le_rfl⟩)
    (fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩)
  monotone' {w s} fn xs ys hrel := by
    match w, s, fn, xs, ys, hrel with
    | _, _, .elem, .cons _ .nil, .cons _ .nil, .cons hxy .nil =>
        change _ = _ at hxy; subst hxy; exact ⟨List.Perm.refl _, le_rfl⟩
    | _, _, .nil, .nil, .nil, .nil => exact ⟨List.Perm.refl _, le_rfl⟩
    | _, _, .append, .cons a₁ (.cons a₂ .nil), .cons b₁ (.cons b₂ .nil),
        .cons ⟨hp₁, hi₁⟩ (.cons ⟨hp₂, hi₂⟩ .nil) =>
        refine ⟨hp₁.append hp₂, ?_⟩
        change listInversions (a₁ ++ a₂) ≤ listInversions (b₁ ++ b₂)
        rw [listInversions_append, listInversions_append,
          crossInversions_perm_left hp₁ a₂, crossInversions_perm_right b₁ hp₂]
        omega

/-- `bubblePermInvPOA` does not satisfy `bubbleSortRule` (witnessed by `m = 2, n = 1`, since
`[2, 1]` has `1` inversion while `[1, 2]` has `0`). -/
theorem not_bubbleSortRule_holdsIn_bubblePermInvPOA :
    ¬ bubbleSortRule.HoldsIn bubblePermInvPOA := by
  intro h
  let θ : ∀ u, TwoNatVars u → BubbleCarrier u
    | .inl .nat, .m => 2
    | .inl .nat, .n => 1
    | .inl .bool, e => PEmpty.elim e
    | .inr _, e => PEmpty.elim e
  have hconcl := h θ
    (fun a ha ↦ by
      rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
      rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
      rfl)
    (fun _ ha ↦ nomatch ha)
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at hconcl
  have hinv : listInversions [2, 1] ≤ listInversions [1, 2] := hconcl.2
  revert hinv
  decide

/-! ### 3. Inversion Semi-Invariant and Termination of `BUBBLE-SORT` -/

/-- Every ordered adjacent swap `BubbleSwapStep l l'` decreases `listInversions` by `1`. -/
theorem bubbleSwapStep_inversions {l l' : List ℕ} (h : BubbleSwapStep l l') :
    listInversions l' + 1 = listInversions l := by
  cases h with
  | @swap l₁ l₂ m n hnm =>
      have hmn_perm : [m, n].Perm [n, m] := List.Perm.swap n m []
      have hl_perm : (l₁ ++ [m, n]).Perm (l₁ ++ [n, m]) :=
        (List.Perm.refl l₁).append hmn_perm
      have hinv_mn : listInversions [m, n] = 1 := by
        simp [listInversions, List.filter, hnm]
      have hnot : ¬ (m < n) := Nat.not_lt.mpr (Nat.le_of_lt hnm)
      have hinv_nm : listInversions [n, m] = 0 := by
        simp [listInversions, List.filter, hnot]
      rw [listInversions_append (l₁ ++ [n, m]) l₂, listInversions_append (l₁ ++ [m, n]) l₂,
        listInversions_append l₁ [n, m], listInversions_append l₁ [m, n],
        crossInversions_perm_right l₁ hmn_perm, crossInversions_perm_left hl_perm l₂,
        hinv_mn, hinv_nm]
      omega

lemma bubbleSwapRel_inversions_le {l l' : List ℕ}
    (h : Relation.ReflTransGen BubbleSwapStep l l') :
    listInversions l' ≤ listInversions l := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
      have hstep := bubbleSwapStep_inversions hs
      omega

lemma bubbleSwapRel_inversions_lt_of_ne {l l' : List ℕ}
    (h : Relation.ReflTransGen BubbleSwapStep l l') (hne : l ≠ l') :
    listInversions l' < listInversions l := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | tail hinit hs =>
      have hle := bubbleSwapRel_inversions_le hinit
      have hstep := bubbleSwapStep_inversions hs
      omega

/-- Termination of `BUBBLE-SORT`: the converse of `BubbleSwapStep` is well-founded. -/
theorem wellFounded_bubbleSwapStep : WellFounded (fun l' l ↦ BubbleSwapStep l l') := by
  refine Subrelation.wf (r := InvImage (· < ·) listInversions) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro l' l h
  change listInversions l' < listInversions l
  have hs := bubbleSwapStep_inversions h
  omega

/-- Operations of `BUBBLE-SORT` extended with the inversion measure `inv : list → nat`. -/
inductive BubbleSortInvOp : List (BubbleDataSort ⊕ Unit) → BubbleDataSort ⊕ Unit → Type where
  /-- Underlying `BUBBLE-SORT` operation symbol. -/
  | base {w s} : BubbleSortOp w s → BubbleSortInvOp w s
  /-- Inversion count operation `inv : list → nat`. -/
  | inv : BubbleSortInvOp [.inr ()] (.inl .nat)

/-- `BUBBLE-SORT` signature extended with `inv : list → nat`. -/
@[reducible] def bubbleSortInvSig : POASignature.{0} := ⟨BubbleDataSort, Unit, BubbleSortInvOp⟩

/-- Underlying `MSAlgebra` of `BUBBLE-SORT` extended with `inv ↦ listInversions`. -/
@[reducible] def bubbleSortInvMS : MSAlgebra.{0, 0} bubbleSortInvSig.toMS where
  carrier := BubbleCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .base g, args => bubbleSortMS.op g args
    | _, _, .inv, .cons l .nil => listInversions l

/-- Expansion of `bubbleSwapPOA` interpreting `inv` as `listInversions`. -/
@[reducible] def bubbleSwapInvPOA : POAlgebra.{0, 0} bubbleSortInvSig where
  toMS := bubbleSortInvMS
  le := bubbleSwapPOA.le
  monotone' {w s} fn _ _ hrel := match w, s, fn with
    | _, _, .base g => bubbleSwapPOA.monotone g (pointwiseRel_change_sig hrel)

/-- Two-system-variable index `{s, s'}` for transition semi-invariants. -/
inductive TwoListVar : Type where
  /-- Source list variable `s`. -/
  | src : TwoListVar
  /-- Target list variable `s'`. -/
  | tgt : TwoListVar

/-- Sort-indexed variable family with two system-sort list variables `src, tgt`. -/
abbrev TwoListVars : BubbleDataSort ⊕ Unit → Type
  | .inl _ => PEmpty
  | .inr _ => TwoListVar

/-- Strict decrease Horn sentence `∀ s s', (s → s') ⇒ (inv(s') < inv(s) = true)`. -/
@[reducible] def bubbleStrictDecrHorn : HornSentence bubbleSortInvSig where
  vars := TwoListVars
  premises :=
    [ .inr
        { sort := ()
          lhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars) (.var TwoListVar.src)
          rhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars) (.var TwoListVar.tgt) } ]
  concl := .inl
    { sort := .inl .bool
      lhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars)
        (.app (.base .lt)
          (.cons (.app BubbleSortInvOp.inv (.cons (.var TwoListVar.tgt) .nil))
            (.cons (.app BubbleSortInvOp.inv (.cons (.var TwoListVar.src) .nil)) .nil)))
      rhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars)
        (.app (.base .btrue) .nil) }

/-- Non-increasing semi-invariant Horn sentence
`∀ s s', (s → s') ⇒ (inv(s) < inv(s') = false)` (equivalently `inv(s') ≤ inv(s)`). -/
@[reducible] def bubbleNonIncrHorn : HornSentence bubbleSortInvSig where
  vars := TwoListVars
  premises :=
    [ .inr
        { sort := ()
          lhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars) (.var TwoListVar.src)
          rhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars) (.var TwoListVar.tgt) } ]
  concl := .inl
    { sort := .inl .bool
      lhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars)
        (.app (.base .lt)
          (.cons (.app BubbleSortInvOp.inv (.cons (.var TwoListVar.src) .nil))
            (.cons (.app BubbleSortInvOp.inv (.cons (.var TwoListVar.tgt) .nil)) .nil)))
      rhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars)
        (.app (.base .bfalse) .nil) }

/-- First-order `POA` sentence asserting strict inversion decrease across distinct reachable
states: `∀ s s', ((s → s') ∧ ¬(s = s')) → (inv(s') < inv(s) = true)`. -/
def bubbleDistinctStrictDecrSent : POASentence bubbleSortInvSig :=
  let vs : MSTerm bubbleSortInvSig.toMS TwoListVars (.inr ()) := .var TwoListVar.src
  let vt : MSTerm bubbleSortInvSig.toMS TwoListVars (.inr ()) := .var TwoListVar.tgt
  let cs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars) vs
  let ct := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars) vt
  .all TwoListVars
    (.imp
      (.conj
        (.trans { sort := (), lhs := cs, rhs := ct })
        (.neg (.eq { sort := .inr (), lhs := cs, rhs := ct })))
      (.eq
        { sort := .inl .bool
          lhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars)
            (.app (.base .lt)
              (.cons (.app BubbleSortInvOp.inv (.cons vt .nil))
                (.cons (.app BubbleSortInvOp.inv (.cons vs .nil)) .nil)))
          rhs := closePOATerm (sig := bubbleSortInvSig) (X := TwoListVars)
            (.app (.base .btrue) .nil) }))

/-- Reflexivity of the transition preorder refutes the unguarded strict Horn sentence
`bubbleStrictDecrHorn` on `bubbleSwapInvPOA` (witnessed by `s = s' = []`). -/
theorem not_bubbleStrictDecrHorn_holdsIn :
    ¬ bubbleStrictDecrHorn.HoldsIn bubbleSwapInvPOA := by
  intro h
  let θ : ∀ u, TwoListVars u → BubbleCarrier u
    | .inl _, x => PEmpty.elim x
    | .inr _, _ => ([] : List ℕ)
  have hconcl := h θ (fun _ ha ↦ nomatch ha) (fun a ha ↦ by
    rw [POAAtom.mem_transSet_iff, List.mem_singleton, Sum.inr.injEq] at ha
    subst ha
    exact .refl)
  rw [POAAtom.realize_inl, eval_expandConstants_closePOATerm,
    eval_expandConstants_closePOATerm] at hconcl
  exact Bool.false_ne_true hconcl

/-- The non-increasing inversion Horn sentence `bubbleNonIncrHorn` holds in `bubbleSwapInvPOA`. -/
theorem bubbleNonIncrHorn_holdsIn : bubbleNonIncrHorn.HoldsIn bubbleSwapInvPOA := by
  intro θ _ htr
  have hstep := htr _ (List.mem_singleton.mpr rfl)
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at hstep
  have hle : listInversions (θ (.inr ()) TwoListVar.tgt) ≤
      listInversions (θ (.inr ()) TwoListVar.src) :=
    bubbleSwapRel_inversions_le hstep
  rw [POAAtom.realize_inl, eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
  exact decide_eq_false (Nat.not_lt.mpr hle)

/-- Every non-identity reachable transition in `bubbleSwapInvPOA` strictly decreases
`listInversions`. -/
theorem bubbleDistinctStrictDecrSent_realize :
    bubbleDistinctStrictDecrSent.Realize bubbleSwapInvPOA := by
  rw [bubbleDistinctStrictDecrSent, POASentence.realize_all]
  intro θ
  simp only [POASentence.realize_imp, POASentence.realize_conj, POASentence.realize_trans,
    POASentence.realize_neg, POASentence.realize_eq]
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm,
    eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
  rintro ⟨htr, hne⟩
  exact decide_eq_true (bubbleSwapRel_inversions_lt_of_ne htr hne)


end Papers.arxiv_2204_12133
