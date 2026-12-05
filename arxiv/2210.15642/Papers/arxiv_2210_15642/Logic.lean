module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Order
public import Mathlib.Order.RelIso.Basic

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Sublists

/-!
# First-order logic and quantifier-alternation fragments over the subword ordering

This module defines the first-order structures `(A*, ≼)` (pure subword ordering),
`(A*, ≼, (w)_{w ∈ S})` (enriched with a set `S ⊆ A*` of constants), and `(A*, ≼, (w)_{w ∈ A*})`
(enriched with all constants), together with the quantifier-alternation fragments `Σᵢ` and `Πᵢ`,
automorphisms of `(A*, ≼)`, and closure/combinator lemmas for building `Σᵢ`-definable relations.

## Main definitions

* `Papers.arxiv_2210_15642.subwordOrderStruct`: the `FirstOrder.Language.order` structure on
  `List A` interpreting `≤` as `List.Sublist`.
* `Papers.arxiv_2210_15642.SubwordAut`: automorphisms of `(A*, ≼)`.
* `Papers.arxiv_2210_15642.AutInvariant`: invariance of a `k`-ary relation under `SubwordAut A`.
* `Papers.arxiv_2210_15642.IsSigmaFormula` / `IsPiFormula`: the prenex quantifier-alternation
  fragments `Σᵢ` and `Πᵢ` of Section 2.
* `Papers.arxiv_2210_15642.SigmaDefinableWith`, `SigmaDefinable`, `SigmaDefinablePure`:
  definability in the `Σᵢ`-fragment over `(A*, ≼, (w)_{w ∈ S})`, `(A*, ≼, (w)_{w ∈ A*})`, and
  `(A*, ≼)`.

## Main results

* `isSigmaFormula_one_iff_isExistential`: `Σ₁`-formulas coincide with Mathlib's `IsExistential`.
* Closure of `SigmaDefinableWith S i` under boolean combinations, existential projection,
  variable reindexing, and monotonicity in `S` and `i`.
* `exists_pure_formula_of_withConstants`: extracting the finitely many constants appearing in a
  `Σᵢ`-formula over `order[[S]]` into fresh free variables of a pure `Σᵢ`-formula.
* `SigmaDefinableWith.subst_constants`: replacing constants in a `Σ_{i+1}`-definable relation when
  each constant is itself `Σ_{i+1}`-definable over another constant set `T`.
-/

public section

namespace Papers.arxiv_2210_15642

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Subword structures and automorphisms -/

/-- The `FirstOrder.Language.order` structure on `List A` interpreting the binary relation symbol
as the (non-contiguous) subword ordering `List.Sublist`. -/
@[instance_reducible]
def subwordOrderStruct (A : Type*) : Language.order.Structure (List A) where
  RelMap
    | .le => fun x => List.Sublist (x 0) (x 1)

/-- Satisfaction of a bounded formula in the pure subword structure `(A*, ≼)`. -/
def RealizeBoundedPure {A α : Type*} {n : ℕ}
    (φ : Language.order.BoundedFormula α n) (v : α → List A) (xs : Fin n → List A) : Prop :=
  let _ := subwordOrderStruct A
  φ.Realize v xs

/-- Satisfaction of a formula in the pure subword structure `(A*, ≼)`. -/
def RealizePure {A α : Type*} (φ : Language.order.Formula α) (v : α → List A) : Prop :=
  let _ := subwordOrderStruct A
  φ.Realize v

/-- Satisfaction of a bounded formula in the subword structure `(A*, ≼, (w)_{w ∈ S})` enriched
with constants from `S ⊆ A*`. -/
def RealizeBoundedWith {A α : Type*} {n : ℕ} (S : Set (List A))
    (φ : Language.order[[S]].BoundedFormula α n) (v : α → List A) (xs : Fin n → List A) : Prop :=
  let _ := subwordOrderStruct A
  φ.Realize v xs

/-- Satisfaction of a formula in the subword structure `(A*, ≼, (w)_{w ∈ S})` enriched with
constants from `S ⊆ A*`. -/
def RealizeWith {A α : Type*} (S : Set (List A))
    (φ : Language.order[[S]].Formula α) (v : α → List A) : Prop :=
  let _ := subwordOrderStruct A
  φ.Realize v

/-- Every term in the pure order language `Language.order` is a variable. -/
theorem orderTerm_eq_var {α : Type*} {n : ℕ} (t : Language.order.Term (α ⊕ Fin n)) :
    ∃ i : α ⊕ Fin n, t = FirstOrder.Language.Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

theorem realizePure_iff_bounded {A α : Type*} (φ : Language.order.Formula α) (v : α → List A) :
    RealizePure φ v ↔ RealizeBoundedPure φ v Fin.elim0 :=
  Iff.rfl

theorem realizeBoundedPure_falsum {A α : Type*} {n : ℕ} (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure (⊥ : Language.order.BoundedFormula α n) v xs ↔ False :=
  Iff.rfl

theorem realizeBoundedPure_var_equal {A α : Type*} {n : ℕ} (i j : α ⊕ Fin n)
    (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure ((Term.var i).bdEqual (Term.var j) : Language.order.BoundedFormula α n) v
      xs ↔ Sum.elim v xs i = Sum.elim v xs j :=
  Iff.rfl

theorem realizeBoundedPure_var_rel {A α : Type*} {n : ℕ} (ts : Fin 2 → α ⊕ Fin n)
    (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure (BoundedFormula.rel Language.orderRel.le fun j => Term.var (ts j)) v xs ↔
      List.Sublist (Sum.elim v xs (ts 0)) (Sum.elim v xs (ts 1)) :=
  Iff.rfl

theorem realizeBoundedPure_equal_iff {A α : Type*} {n : ℕ}
    (t₁ t₂ : Language.order.Term (α ⊕ Fin n)) :
    ∃ i j : α ⊕ Fin n, ∀ (v : α → List A) (xs : Fin n → List A),
      RealizeBoundedPure (t₁.bdEqual t₂) v xs ↔ Sum.elim v xs i = Sum.elim v xs j := by
  obtain ⟨i, rfl⟩ := orderTerm_eq_var t₁; obtain ⟨j, rfl⟩ := orderTerm_eq_var t₂
  exact ⟨i, j, realizeBoundedPure_var_equal i j⟩

theorem realizeBoundedPure_rel_iff {A α : Type*} {n l : ℕ}
    (R : Language.order.Relations l) (ts : Fin l → Language.order.Term (α ⊕ Fin n)) :
    ∃ i j : α ⊕ Fin n, ∀ (v : α → List A) (xs : Fin n → List A),
      RealizeBoundedPure (BoundedFormula.rel R ts) v xs ↔
        List.Sublist (Sum.elim v xs i) (Sum.elim v xs j) := by
  cases R; obtain ⟨i, hi⟩ := orderTerm_eq_var (ts 0); obtain ⟨j, hj⟩ := orderTerm_eq_var (ts 1)
  refine ⟨i, j, fun v xs => ?_⟩
  let _ := subwordOrderStruct A
  change List.Sublist ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs)) ↔ _
  rw [hi, hj]; rfl

theorem realizeBoundedPure_imp {A α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.order.BoundedFormula α n) (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure (φ₁.imp φ₂) v xs ↔
      (RealizeBoundedPure φ₁ v xs → RealizeBoundedPure φ₂ v xs) :=
  Iff.rfl

theorem realizeBoundedPure_all {A α : Type*} {n : ℕ}
    (φ : Language.order.BoundedFormula α (n + 1)) (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure φ.all v xs ↔ ∀ x : List A, RealizeBoundedPure φ v (Fin.snoc xs x) :=
  Iff.rfl

theorem realizeBoundedPure_ex {A α : Type*} {n : ℕ}
    (φ : Language.order.BoundedFormula α (n + 1)) (v : α → List A) (xs : Fin n → List A) :
    RealizeBoundedPure φ.ex v xs ↔ ∃ x : List A, RealizeBoundedPure φ v (Fin.snoc xs x) := by
  let _ := subwordOrderStruct A
  exact BoundedFormula.realize_ex

/-- An automorphism of the pure subword structure `(A*, ≼)`: a bijection `A* ≃ A*` preserving and
reflecting `List.Sublist`. -/
abbrev SubwordAut (A : Type*) :=
  RelIso (fun u v : List A => List.Sublist u v) (fun u v : List A => List.Sublist u v)

/-- A `k`-ary relation `R ⊆ (A*)^k` is automorphism-invariant if every automorphism of `(A*, ≼)`
preserves and reflects membership in `R`. -/
def AutInvariant {A : Type*} {k : ℕ} (R : (Fin k → List A) → Prop) : Prop :=
  ∀ (α : SubwordAut A) (v : Fin k → List A), R v ↔ R (fun i => α (v i))

theorem autInvariant_iff {A : Type*} {k : ℕ} {R : (Fin k → List A) → Prop} :
    AutInvariant R ↔ ∀ (α : SubwordAut A) (v : Fin k → List A), R v ↔ R (fun i => α (v i)) :=
  Iff.rfl

/-- A word morphism induced by a permutation of the alphabet is an automorphism of `(A*, ≼)`. -/
def subwordAutOfPerm {A : Type*} (σ : Equiv.Perm A) : SubwordAut A where
  toEquiv :=
    { toFun := List.map σ
      invFun := List.map σ.symm
      left_inv := fun w => by simp [List.map_map]
      right_inv := fun w => by simp [List.map_map] }
  map_rel_iff' := by
    intro u v
    constructor
    · intro h
      have h' := h.map σ.symm
      simpa [List.map_map] using h'
    · exact fun h => h.map σ

theorem subwordAutOfPerm_apply {A : Type*} (σ : Equiv.Perm A) (w : List A) :
    subwordAutOfPerm σ w = w.map σ := by rfl

/-- Word reversal is an automorphism of `(A*, ≼)`. -/
def subwordAutReverse (A : Type*) : SubwordAut A where
  toEquiv :=
    { toFun := List.reverse
      invFun := List.reverse
      left_inv := List.reverse_reverse
      right_inv := List.reverse_reverse }
  map_rel_iff' := by
    intro u v
    exact List.reverse_sublist

theorem subwordAutReverse_apply {A : Type*} (w : List A) :
    subwordAutReverse A w = w.reverse := by rfl

/-- Any `SubwordAut A` induces a `Language.order.Equiv` on `(List A, subwordOrderStruct A)`. -/
def subwordAutToOrderEquiv {A : Type*} (α : SubwordAut A) :
    let _ := subwordOrderStruct A
    List A ≃[Language.order] List A :=
  let _ := subwordOrderStruct A
  { toEquiv := α.toEquiv
    map_fun' := fun f _ => nomatch f
    map_rel' := fun r x => by
      cases r
      exact α.map_rel_iff }

/-! ### Quantifier-alternation fragments `Σᵢ` and `Πᵢ` -/

section FragmentDefs

universe u v w

/-- Prepending a block of `≥ 0` existential quantifiers to a formula satisfying `P`. -/
inductive ExClosure {L : Language.{u, v}} {α : Type w}
    (P : ∀ (n : ℕ), L.BoundedFormula α n → Prop) :
    (n : ℕ) → L.BoundedFormula α n → Prop
  | base {n : ℕ} {φ : L.BoundedFormula α n} (h : P n φ) : ExClosure P n φ
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : ExClosure P (n + 1) φ) :
      ExClosure P n φ.ex

/-- Prepending a block of `≥ 0` universal quantifiers to a formula satisfying `P`. -/
inductive AllClosure {L : Language.{u, v}} {α : Type w}
    (P : ∀ (n : ℕ), L.BoundedFormula α n → Prop) :
    (n : ℕ) → L.BoundedFormula α n → Prop
  | base {n : ℕ} {φ : L.BoundedFormula α n} (h : P n φ) : AllClosure P n φ
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : AllClosure P (n + 1) φ) :
      AllClosure P n φ.all

/-- The quantifier-alternation hierarchy of prenex bounded formulas: `true` denotes `Σᵢ` and
`false` denotes `Πᵢ`. At level `0`, both coincide with quantifier-free formulas (`IsQF`). -/
def IsAlternatingFormula {L : Language.{u, v}} {α : Type w} :
    Bool → ℕ → (n : ℕ) → L.BoundedFormula α n → Prop
  | _, 0, _, φ => φ.IsQF
  | true, i + 1, n, φ => ExClosure (IsAlternatingFormula false i) n φ
  | false, i + 1, n, φ => AllClosure (IsAlternatingFormula true i) n φ

/-- A bounded formula belongs to the `Σᵢ`-fragment (Section 2). -/
abbrev IsSigmaFormula {L : Language.{u, v}} {α : Type w} (i : ℕ) {n : ℕ}
    (φ : L.BoundedFormula α n) : Prop :=
  IsAlternatingFormula true i n φ

/-- A bounded formula belongs to the `Πᵢ`-fragment (Section 2). -/
abbrev IsPiFormula {L : Language.{u, v}} {α : Type w} (i : ℕ) {n : ℕ}
    (φ : L.BoundedFormula α n) : Prop :=
  IsAlternatingFormula false i n φ

end FragmentDefs

section FragmentProperties

variable {L L' : Language} {α β : Type*}

theorem isSigmaFormula_zero_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    IsSigmaFormula 0 φ ↔ φ.IsQF := Iff.rfl

theorem isPiFormula_zero_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    IsPiFormula 0 φ ↔ φ.IsQF := Iff.rfl

theorem isSigmaFormula_succ_iff {n i : ℕ} {φ : L.BoundedFormula α n} :
    IsSigmaFormula (i + 1) φ ↔ ExClosure (fun _ ψ => IsPiFormula i ψ) n φ := Iff.rfl

theorem isPiFormula_succ_iff {n i : ℕ} {φ : L.BoundedFormula α n} :
    IsPiFormula (i + 1) φ ↔ AllClosure (fun _ ψ => IsSigmaFormula i ψ) n φ := Iff.rfl

theorem isSigmaFormula_one_iff_isExistential {n : ℕ} {φ : L.BoundedFormula α n} :
    IsSigmaFormula 1 φ ↔ φ.IsExistential := by
  constructor
  · intro h
    induction h with
    | base hq => exact hq.isExistential
    | ex _ ih => exact ih.ex
  · intro h
    induction h with
    | of_isQF hq => exact ExClosure.base hq
    | ex _ ih => exact ExClosure.ex ih

theorem isPiFormula_one_iff_isUniversal {n : ℕ} {φ : L.BoundedFormula α n} :
    IsPiFormula 1 φ ↔ φ.IsUniversal := by
  constructor
  · intro h
    induction h with
    | base hq => exact hq.isUniversal
    | all _ ih => exact ih.all
  · intro h
    induction h with
    | of_isQF hq => exact AllClosure.base hq
    | all _ ih => exact AllClosure.all ih

theorem IsAlternatingFormula.mono_succ {b : Bool} {i : ℕ} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n},
      IsAlternatingFormula b i n φ → IsAlternatingFormula b (i + 1) n φ := by
  induction i generalizing b with
  | zero =>
    intro n φ h
    cases b with
    | true => exact ExClosure.base h
    | false => exact AllClosure.base h
  | succ i ih =>
    intro n φ h
    cases b with
    | true =>
      induction h with
      | base hp => exact ExClosure.base (ih hp)
      | ex _ ih' => exact ExClosure.ex ih'
    | false =>
      induction h with
      | base hs => exact AllClosure.base (ih hs)
      | all _ ih' => exact AllClosure.all ih'

theorem IsSigmaFormula.of_le {n i j : ℕ} {φ : L.BoundedFormula α n}
    (h : IsSigmaFormula i φ) (hij : i ≤ j) : IsSigmaFormula j φ := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.mono_succ

theorem IsPiFormula.of_le {n i j : ℕ} {φ : L.BoundedFormula α n}
    (h : IsPiFormula i φ) (hij : i ≤ j) : IsPiFormula j φ := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.mono_succ

theorem IsSigmaFormula.of_isQF_le {n i : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    IsSigmaFormula i φ :=
  IsSigmaFormula.of_le (i := 0) h (Nat.zero_le i)

theorem IsPiFormula.of_isQF_le {n i : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    IsPiFormula i φ :=
  IsPiFormula.of_le (i := 0) h (Nat.zero_le i)

theorem IsAlternatingFormula.relabel {b : Bool} {i : ℕ} :
    ∀ {m n : ℕ} {φ : L.BoundedFormula α m} (f : α → β ⊕ Fin n),
      IsAlternatingFormula b i m φ → IsAlternatingFormula b i (n + m) (φ.relabel f) := by
  induction i generalizing b with
  | zero =>
    intro m n φ f h
    cases b <;> exact BoundedFormula.IsQF.relabel h f
  | succ i ih =>
    intro m n φ f h
    cases b with
    | true =>
      induction h with
      | base hp => exact ExClosure.base (ih f hp)
      | ex _ ih' =>
        rw [BoundedFormula.relabel_ex]
        exact ExClosure.ex ih'
    | false =>
      induction h with
      | base hs => exact AllClosure.base (ih f hs)
      | all _ ih' =>
        rw [BoundedFormula.relabel_all]
        exact AllClosure.all ih'

theorem IsSigmaFormula.relabel {m n i : ℕ} {φ : L.BoundedFormula α m} (h : IsSigmaFormula i φ)
    (f : α → β ⊕ Fin n) : IsSigmaFormula i (φ.relabel f) :=
  IsAlternatingFormula.relabel f h

theorem IsPiFormula.relabel {m n i : ℕ} {φ : L.BoundedFormula α m} (h : IsPiFormula i φ)
    (f : α → β ⊕ Fin n) : IsPiFormula i (φ.relabel f) :=
  IsAlternatingFormula.relabel f h

theorem IsAlternatingFormula.castLE {b : Bool} {i : ℕ} :
    ∀ {l n : ℕ} {φ : L.BoundedFormula α l} (hln : l ≤ n),
      IsAlternatingFormula b i l φ → IsAlternatingFormula b i n (φ.castLE hln) := by
  induction i generalizing b with
  | zero =>
    intro l n φ hln h
    cases b <;> exact BoundedFormula.IsQF.castLE h
  | succ i ih =>
    intro l n φ hln h
    cases b with
    | true =>
      induction h generalizing n with
      | base hp => exact ExClosure.base (ih hln hp)
      | ex _ ih' => exact ExClosure.ex (ih' (Nat.succ_le_succ hln))
    | false =>
      induction h generalizing n with
      | base hs => exact AllClosure.base (ih hln hs)
      | all _ ih' => exact AllClosure.all (ih' (Nat.succ_le_succ hln))

theorem IsAlternatingFormula.liftAt {b : Bool} {i : ℕ} :
    ∀ {l k m : ℕ} {φ : L.BoundedFormula α l},
      IsAlternatingFormula b i l φ → IsAlternatingFormula b i (l + k) (φ.liftAt k m) := by
  induction i generalizing b with
  | zero =>
    intro l k m φ h
    cases b <;> exact BoundedFormula.IsQF.liftAt h
  | succ i ih =>
    intro l k m φ h
    cases b with
    | true =>
      induction h with
      | base hp => exact ExClosure.base (ih hp)
      | @ex l' ψ _ ih' =>
        have hstep : ψ.ex.liftAt k m = ((ψ.liftAt k m).castLE (by omega)).ex := by
          simp only [BoundedFormula.liftAt, BoundedFormula.ex, BoundedFormula.not,
            BoundedFormula.mapTermRel, BoundedFormula.castLE]
          rfl
        rw [hstep]
        exact ExClosure.ex (ih'.castLE (by omega))
    | false =>
      induction h with
      | base hs => exact AllClosure.base (ih hs)
      | @all l' ψ _ ih' =>
        have hstep : ψ.all.liftAt k m = ((ψ.liftAt k m).castLE (by omega)).all := by
          simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
        rw [hstep]
        exact AllClosure.all (ih'.castLE (by omega))

theorem isAtomic_onBoundedFormula (g : L →ᴸ L') {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsAtomic) : (g.onBoundedFormula φ).IsAtomic := by
  cases h with
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal _ _
  | rel R ts => exact BoundedFormula.IsAtomic.rel _ _

theorem isQF_onBoundedFormula (g : L →ᴸ L') {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) : (g.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha => exact (isAtomic_onBoundedFormula g ha).isQF
  | imp _ _ ih1 ih2 => exact ih1.imp ih2

theorem IsAlternatingFormula.onBoundedFormula (g : L →ᴸ L') {b : Bool} {i : ℕ} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n},
      IsAlternatingFormula b i n φ → IsAlternatingFormula b i n (g.onBoundedFormula φ) := by
  induction i generalizing b with
  | zero =>
    intro n φ h
    cases b <;> exact isQF_onBoundedFormula g h
  | succ i ih =>
    intro n φ h
    cases b with
    | true =>
      induction h with
      | base hp => exact ExClosure.base (ih hp)
      | ex _ ih' => exact ExClosure.ex ih'
    | false =>
      induction h with
      | base hs => exact AllClosure.base (ih hs)
      | all _ ih' => exact AllClosure.all ih'

theorem IsSigmaFormula.onBoundedFormula (g : L →ᴸ L') {n i : ℕ} {φ : L.BoundedFormula α n}
    (h : IsSigmaFormula i φ) : IsSigmaFormula i (g.onBoundedFormula φ) :=
  IsAlternatingFormula.onBoundedFormula g h

theorem IsPiFormula.onBoundedFormula (g : L →ᴸ L') {n i : ℕ} {φ : L.BoundedFormula α n}
    (h : IsPiFormula i φ) : IsPiFormula i (g.onBoundedFormula φ) :=
  IsAlternatingFormula.onBoundedFormula g h

/-! ### Negation, conjunction, and disjunction normal forms in `Σᵢ` / `Πᵢ` -/

theorem exists_neg_alternating {M : Type*} [L.Structure M] {b : Bool} {i : ℕ} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), IsAlternatingFormula b i n φ →
      ∃ ψ : L.BoundedFormula α n, IsAlternatingFormula (!b) i n ψ ∧
        ∀ v xs, ψ.Realize (M := M) v xs ↔ ¬ φ.Realize (M := M) v xs := by
  induction i generalizing b with
  | zero =>
    intro n φ h
    cases b
    · exact ⟨φ.not, h.not, fun _ _ => BoundedFormula.realize_not⟩
    · exact ⟨φ.not, h.not, fun _ _ => BoundedFormula.realize_not⟩
  | succ i ih =>
    intro n φ h
    cases b with
    | true =>
      induction h with
      | base hp =>
        obtain ⟨ψ, hψ, hr⟩ := ih _ hp
        exact ⟨ψ, AllClosure.base hψ, hr⟩
      | ex _ ih' =>
        obtain ⟨ψ, hψ, hr⟩ := ih'
        refine ⟨ψ.all, AllClosure.all hψ, fun v xs => ?_⟩
        simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, hr, not_exists]
    | false =>
      induction h with
      | base hs =>
        obtain ⟨ψ, hψ, hr⟩ := ih _ hs
        exact ⟨ψ, ExClosure.base hψ, hr⟩
      | all _ ih' =>
        obtain ⟨ψ, hψ, hr⟩ := ih'
        refine ⟨ψ.ex, ExClosure.ex hψ, fun v xs => ?_⟩
        simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, hr, not_forall]

theorem exists_pi_not_of_sigma {M : Type*} [L.Structure M] {n i : ℕ}
    {φ : L.BoundedFormula α n} (h : IsSigmaFormula i φ) :
    ∃ ψ : L.BoundedFormula α n, IsPiFormula i ψ ∧
      ∀ v xs, ψ.Realize (M := M) v xs ↔ ¬ φ.Realize (M := M) v xs :=
  exists_neg_alternating (b := true) φ h

theorem exists_sigma_not_of_pi {M : Type*} [L.Structure M] {n i : ℕ}
    {φ : L.BoundedFormula α n} (h : IsPiFormula i φ) :
    ∃ ψ : L.BoundedFormula α n, IsSigmaFormula i ψ ∧
      ∀ v xs, ψ.Realize (M := M) v xs ↔ ¬ φ.Realize (M := M) v xs :=
  exists_neg_alternating (b := false) φ h

theorem exists_and_or_alternating {M : Type*} [L.Structure M] [Nonempty M] {i : ℕ} :
    ∀ (b : Bool) {n : ℕ} (φ ψ : L.BoundedFormula α n),
      IsAlternatingFormula b i n φ → IsAlternatingFormula b i n ψ →
      (∃ χ : L.BoundedFormula α n, IsAlternatingFormula b i n χ ∧
        ∀ v xs, χ.Realize (M := M) v xs ↔
          φ.Realize (M := M) v xs ∧ ψ.Realize (M := M) v xs) ∧
      (∃ χ : L.BoundedFormula α n, IsAlternatingFormula b i n χ ∧
        ∀ v xs, χ.Realize (M := M) v xs ↔
          φ.Realize (M := M) v xs ∨ ψ.Realize (M := M) v xs) := by
  induction i with
  | zero =>
    intro b n φ ψ hφ hψ
    cases b <;> exact ⟨⟨φ ⊓ ψ, hφ.inf hψ, fun _ _ => BoundedFormula.realize_inf⟩,
      ⟨φ ⊔ ψ, hφ.sup hψ, fun _ _ => BoundedFormula.realize_sup⟩⟩
  | succ i ih =>
    have hTrue : ∀ {n : ℕ} (φ ψ : L.BoundedFormula α n),
        IsAlternatingFormula true (i + 1) n φ → IsAlternatingFormula true (i + 1) n ψ →
        (∃ χ : L.BoundedFormula α n, IsAlternatingFormula true (i + 1) n χ ∧
          ∀ v xs, χ.Realize (M := M) v xs ↔
            φ.Realize (M := M) v xs ∧ ψ.Realize (M := M) v xs) ∧
        (∃ χ : L.BoundedFormula α n, IsAlternatingFormula true (i + 1) n χ ∧
          ∀ v xs, χ.Realize (M := M) v xs ↔
            φ.Realize (M := M) v xs ∨ ψ.Realize (M := M) v xs) := by
      intro n φ ψ hφ hψ
      induction hφ with
      | base hφp =>
        induction hψ with
        | base hψp =>
          obtain ⟨⟨χ₁, hχ₁, hr₁⟩, ⟨χ₂, hχ₂, hr₂⟩⟩ := ih false _ _ hφp hψp
          exact ⟨⟨χ₁, ExClosure.base hχ₁, hr₁⟩, ⟨χ₂, ExClosure.base hχ₂, hr₂⟩⟩
        | @ex n' ψ' _ ihψ =>
          obtain ⟨⟨χ₁, hχ₁, hr₁⟩, ⟨χ₂, hχ₂, hr₂⟩⟩ := ihψ (hφp.liftAt (k := 1) (m := n'))
          constructor
          · refine ⟨χ₁.ex, ExClosure.ex hχ₁, fun v xs => ?_⟩
            simp only [BoundedFormula.realize_ex, hr₁, BoundedFormula.realize_liftAt_one_self,
              Fin.snoc_comp_castSucc]
            exact exists_and_left
          · refine ⟨χ₂.ex, ExClosure.ex hχ₂, fun v xs => ?_⟩
            simp only [BoundedFormula.realize_ex, hr₂, BoundedFormula.realize_liftAt_one_self,
              Fin.snoc_comp_castSucc, exists_or, exists_const]
      | @ex n' φ' _ ihφ =>
        obtain ⟨⟨χ₁, hχ₁, hr₁⟩, ⟨χ₂, hχ₂, hr₂⟩⟩ := ihφ _ (hψ.liftAt (k := 1) (m := n'))
        constructor
        · refine ⟨χ₁.ex, ExClosure.ex hχ₁, fun v xs => ?_⟩
          simp only [BoundedFormula.realize_ex, hr₁, BoundedFormula.realize_liftAt_one_self,
            Fin.snoc_comp_castSucc]
          exact exists_and_right
        · refine ⟨χ₂.ex, ExClosure.ex hχ₂, fun v xs => ?_⟩
          simp only [BoundedFormula.realize_ex, hr₂, BoundedFormula.realize_liftAt_one_self,
            Fin.snoc_comp_castSucc, exists_or, exists_const]
    intro b n φ ψ hφ hψ
    cases b with
    | true => exact hTrue φ ψ hφ hψ
    | false =>
      obtain ⟨φ', hφ', hrφ⟩ := exists_sigma_not_of_pi (M := M) hφ
      obtain ⟨ψ', hψ', hrψ⟩ := exists_sigma_not_of_pi (M := M) hψ
      obtain ⟨⟨χand, hχand, hrand⟩, ⟨χor, hχor, hror⟩⟩ := hTrue φ' ψ' hφ' hψ'
      obtain ⟨ρ₁, hρ₁, hrρ₁⟩ := exists_pi_not_of_sigma (M := M) hχor
      obtain ⟨ρ₂, hρ₂, hrρ₂⟩ := exists_pi_not_of_sigma (M := M) hχand
      refine ⟨⟨ρ₁, hρ₁, fun v xs => ?_⟩, ⟨ρ₂, hρ₂, fun v xs => ?_⟩⟩
      · simp only [hrρ₁, hror, hrφ, hrψ, not_or, not_not]
      · simp only [hrρ₂, hrand, hrφ, hrψ, not_and_or, not_not]

theorem exists_sigma_and {M : Type*} [L.Structure M] [Nonempty M] {n i : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : IsSigmaFormula i φ) (hψ : IsSigmaFormula i ψ) :
    ∃ χ : L.BoundedFormula α n, IsSigmaFormula i χ ∧
      ∀ v xs, χ.Realize (M := M) v xs ↔ φ.Realize (M := M) v xs ∧ ψ.Realize (M := M) v xs :=
  (exists_and_or_alternating true φ ψ hφ hψ).1

theorem exists_sigma_or {M : Type*} [L.Structure M] [Nonempty M] {n i : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : IsSigmaFormula i φ) (hψ : IsSigmaFormula i ψ) :
    ∃ χ : L.BoundedFormula α n, IsSigmaFormula i χ ∧
      ∀ v xs, χ.Realize (M := M) v xs ↔ φ.Realize (M := M) v xs ∨ ψ.Realize (M := M) v xs :=
  (exists_and_or_alternating true φ ψ hφ hψ).2

theorem exists_pi_and {M : Type*} [L.Structure M] [Nonempty M] {n i : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : IsPiFormula i φ) (hψ : IsPiFormula i ψ) :
    ∃ χ : L.BoundedFormula α n, IsPiFormula i χ ∧
      ∀ v xs, χ.Realize (M := M) v xs ↔ φ.Realize (M := M) v xs ∧ ψ.Realize (M := M) v xs :=
  (exists_and_or_alternating false φ ψ hφ hψ).1

theorem exists_pi_or {M : Type*} [L.Structure M] [Nonempty M] {n i : ℕ}
    {φ ψ : L.BoundedFormula α n} (hφ : IsPiFormula i φ) (hψ : IsPiFormula i ψ) :
    ∃ χ : L.BoundedFormula α n, IsPiFormula i χ ∧
      ∀ v xs, χ.Realize (M := M) v xs ↔ φ.Realize (M := M) v xs ∨ ψ.Realize (M := M) v xs :=
  (exists_and_or_alternating false φ ψ hφ hψ).2

end FragmentProperties

/-! ### Constant extraction for `Language.order[[S]]` formulas -/

section ConstantExtraction

variable {A : Type*}

/-- The finite set of constants from `S` occurring in an `order[[S]]`-term. -/
def termConsts {S : Set (List A)} {α : Type*} :
    Language.order[[S]].Term α → Finset S
  | .var _ => ∅
  | .func (l := 0) (.inr c) _ => {(c : S)}
  | .func (l := _) (.inl f) _ => nomatch f
  | .func (l := _ + 1) (.inr f) _ => nomatch f

/-- The finite set of constants from `S` occurring in an `order[[S]]`-bounded formula. -/
def formulaConsts {S : Set (List A)} {α : Type*} [DecidableEq S] :
    ∀ {n : ℕ}, Language.order[[S]].BoundedFormula α n → Finset S
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => termConsts t₁ ∪ termConsts t₂
  | _, .rel _ ts => Finset.univ.biUnion fun i => termConsts (ts i)
  | _, .imp φ ψ => formulaConsts φ ∪ formulaConsts ψ
  | _, .all φ => formulaConsts φ

/-- Replace every constant `c ∈ S` occurring in an `order[[S]]`-term (all drawn from `cs`) by the
corresponding fresh free variable in `Fin (k + cs.length)`. -/
def termToPure {S : Set (List A)} {k n : ℕ} [DecidableEq S] (cs : List S)
    (t : Language.order[[S]].Term (Fin k ⊕ Fin n))
    (ht : ∀ c ∈ termConsts t, c ∈ cs) :
    Language.order.Term (Fin (k + cs.length) ⊕ Fin n) :=
  match t with
  | .var (.inl i) => .var (.inl (Fin.castAdd cs.length i))
  | .var (.inr j) => .var (.inr j)
  | .func (l := 0) (.inr (c : S)) _ =>
      have hc : c ∈ cs := ht c (Finset.mem_singleton_self c)
      .var (.inl (Fin.natAdd k ⟨cs.idxOf c, List.idxOf_lt_length_iff.mpr hc⟩))
  | .func (l := _) (.inl f) _ => nomatch f
  | .func (l := _ + 1) (.inr f) _ => nomatch f

/-- Replace every constant `c ∈ S` occurring in an `order[[S]]`-bounded formula (all drawn from
`cs`) by the corresponding fresh free variable in `Fin (k + cs.length)`. -/
def formulaToPure {S : Set (List A)} {k : ℕ} [DecidableEq S] (cs : List S) :
    ∀ {n : ℕ} (φ : Language.order[[S]].BoundedFormula (Fin k) n),
      (∀ c ∈ formulaConsts φ, c ∈ cs) →
      Language.order.BoundedFormula (Fin (k + cs.length)) n
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h =>
      .equal (termToPure cs t₁ fun c hc => h c (Finset.mem_union_left _ hc))
             (termToPure cs t₂ fun c hc => h c (Finset.mem_union_right _ hc))
  | _, .rel (.inl r) ts, h =>
      .rel r fun i => termToPure cs (ts i) fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)
  | _, .rel (.inr r) _, _ => nomatch r
  | _, .imp φ ψ, h =>
      .imp (formulaToPure cs φ fun c hc => h c (Finset.mem_union_left _ hc))
           (formulaToPure cs ψ fun c hc => h c (Finset.mem_union_right _ hc))
  | _, .all φ, h =>
      .all (formulaToPure cs φ h)

private theorem termToPure_realize {S : Set (List A)} {k n : ℕ} [DecidableEq S] (cs : List S)
    (t : Language.order[[S]].Term (Fin k ⊕ Fin n))
    (ht : ∀ c ∈ termConsts t, c ∈ cs)
    (v : Fin k → List A) (xs : Fin n → List A) :
    let _ := subwordOrderStruct A
    (termToPure cs t ht).realize
        (Sum.elim (Fin.append v (fun j : Fin cs.length => (cs.get j : List A))) xs) =
      t.realize (Sum.elim v xs) := by
  let _ := subwordOrderStruct A
  match t with
  | .var (.inl i) =>
    simp [termToPure, Fin.append_left]
  | .var (.inr j) =>
    simp [termToPure]
  | .func (l := 0) (.inr (c : S)) ts =>
    simp only [termToPure, Term.realize, Sum.elim_inl, Fin.append_right, List.get_eq_getElem]
    rw [List.getElem_idxOf, Language.withConstants_funMap_sumInr]
    rfl
  | .func (l := _) (.inl f) _ => exact nomatch f
  | .func (l := _ + 1) (.inr f) _ => exact nomatch f

theorem formulaToPure_realize {S : Set (List A)} {k n : ℕ} [DecidableEq S] (cs : List S)
    (φ : Language.order[[S]].BoundedFormula (Fin k) n)
    (hφ : ∀ c ∈ formulaConsts φ, c ∈ cs)
    (v : Fin k → List A) (xs : Fin n → List A) :
    RealizeBoundedPure (formulaToPure cs φ hφ)
        (Fin.append v (fun j : Fin cs.length => (cs.get j : List A))) xs ↔
      RealizeBoundedWith S φ v xs := by
  let _ := subwordOrderStruct A
  unfold RealizeBoundedPure RealizeBoundedWith
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change ((termToPure cs t₁ _).realize _ = (termToPure cs t₂ _).realize _) ↔
      (t₁.realize _ = t₂.realize _)
    rw [termToPure_realize, termToPure_realize]
  | rel r ts =>
    cases r with
    | inl r =>
      have hts : (fun i => (termToPure cs (ts i) (fun c hc =>
          hφ c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩))).realize
          (Sum.elim (Fin.append v (fun j : Fin cs.length => (cs.get j : List A))) xs)) =
          (fun i => (ts i).realize (Sum.elim v xs)) := by
        funext i
        exact termToPure_realize cs (ts i) _ v xs
      change Structure.RelMap (L := Language.order) r _ ↔
        Structure.RelMap (L := Language.order[[S]]) (Sum.inl r) _
      rw [hts]
      rfl
    | inr r => exact nomatch r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change (BoundedFormula.Realize (formulaToPure cs φ₁ _) _ xs →
        BoundedFormula.Realize (formulaToPure cs φ₂ _) _ xs) ↔
      (BoundedFormula.Realize φ₁ v xs → BoundedFormula.Realize φ₂ v xs)
    exact imp_congr (ih₁ _ xs) (ih₂ _ xs)
  | all φ ih =>
    change (∀ x, BoundedFormula.Realize (formulaToPure cs φ hφ) _ (Fin.snoc xs x)) ↔
      (∀ x, BoundedFormula.Realize φ v (Fin.snoc xs x))
    exact forall_congr' fun x => ih hφ (Fin.snoc xs x)

private theorem formulaToPure_isAtomic {S : Set (List A)} {k n : ℕ} [DecidableEq S] (cs : List S)
    {φ : Language.order[[S]].BoundedFormula (Fin k) n}
    (hφ : ∀ c ∈ formulaConsts φ, c ∈ cs) (ha : φ.IsAtomic) :
    (formulaToPure cs φ hφ).IsAtomic := by
  cases ha with
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal _ _
  | rel R ts =>
    cases R with
    | inl r => exact BoundedFormula.IsAtomic.rel r _
    | inr r => exact nomatch r

private theorem formulaToPure_isQF {S : Set (List A)} {k n : ℕ} [DecidableEq S] (cs : List S)
    {φ : Language.order[[S]].BoundedFormula (Fin k) n}
    (hφ : ∀ c ∈ formulaConsts φ, c ∈ cs) (hq : φ.IsQF) :
    (formulaToPure cs φ hφ).IsQF := by
  induction hq with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha => exact (formulaToPure_isAtomic cs hφ ha).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

private theorem formulaToPure_ex {S : Set (List A)} {k n : ℕ} [DecidableEq S] (cs : List S)
    (φ : Language.order[[S]].BoundedFormula (Fin k) (n + 1))
    (hφ : ∀ c ∈ formulaConsts φ.ex, c ∈ cs) :
    formulaToPure cs φ.ex hφ = (formulaToPure cs φ fun c hc => hφ c (by
      simpa [BoundedFormula.ex, BoundedFormula.not, formulaConsts] using hc)).ex :=
  rfl

private theorem formulaToPure_alternating {S : Set (List A)} {k : ℕ} [DecidableEq S]
    (cs : List S) {b : Bool} {i : ℕ} :
    ∀ {n : ℕ} (φ : Language.order[[S]].BoundedFormula (Fin k) n)
      (hφ : ∀ c ∈ formulaConsts φ, c ∈ cs),
      IsAlternatingFormula b i n φ → IsAlternatingFormula b i n (formulaToPure cs φ hφ) := by
  induction i generalizing b with
  | zero =>
    intro n φ hφ h
    cases b <;> exact formulaToPure_isQF cs hφ h
  | succ i ih =>
    intro n φ hφ h
    cases b with
    | true =>
      induction h with
      | base hp => exact ExClosure.base (ih _ hφ hp)
      | ex _ ih' =>
        rw [formulaToPure_ex]
        exact ExClosure.ex (ih' _)
    | false =>
      induction h with
      | base hs => exact AllClosure.base (ih _ hφ hs)
      | all _ ih' => exact AllClosure.all (ih' hφ)

/-- Any `Σᵢ`-formula over `order[[S]]` can be converted to a pure `Σᵢ`-formula over `order`
by replacing the finitely many constants occurring in it with fresh free variables. -/
theorem exists_pure_formula_of_withConstants {S : Set (List A)} {k i : ℕ}
    (φ : Language.order[[S]].Formula (Fin k)) (hφ : IsSigmaFormula i φ) :
    ∃ (cs : List S) (ψ : Language.order.Formula (Fin (k + cs.length))),
      IsSigmaFormula i ψ ∧
      ∀ v : Fin k → List A,
        RealizeWith S φ v ↔
          RealizePure ψ (Fin.append v (fun j : Fin cs.length => (cs.get j : List A))) := by
  classical
  let cs := (formulaConsts φ).toList
  have hcs : ∀ c ∈ formulaConsts φ, c ∈ cs := fun c hc => Finset.mem_toList.mpr hc
  refine ⟨cs, formulaToPure cs φ hcs, formulaToPure_alternating cs φ hcs hφ, fun v => ?_⟩
  exact (formulaToPure_realize cs φ hcs v Fin.elim0).symm

/-- Any `Πᵢ`-formula over `order[[S]]` can be converted to a pure `Πᵢ`-formula over `order`
by replacing the finitely many constants occurring in it with fresh free variables. -/
theorem exists_pure_formula_of_withConstants_pi {S : Set (List A)} {k i : ℕ}
    (φ : Language.order[[S]].Formula (Fin k)) (hφ : IsPiFormula i φ) :
    ∃ (cs : List S) (ψ : Language.order.Formula (Fin (k + cs.length))),
      IsPiFormula i ψ ∧
      ∀ v : Fin k → List A,
        RealizeWith S φ v ↔
          RealizePure ψ (Fin.append v (fun j : Fin cs.length => (cs.get j : List A))) := by
  classical
  let cs := (formulaConsts φ).toList
  have hcs : ∀ c ∈ formulaConsts φ, c ∈ cs := fun c hc => Finset.mem_toList.mpr hc
  refine ⟨cs, formulaToPure cs φ hcs, formulaToPure_alternating cs φ hcs hφ, fun v => ?_⟩
  exact (formulaToPure_realize cs φ hcs v Fin.elim0).symm

end ConstantExtraction

/-! ### Definability definitions -/

/-- A `k`-ary relation `R` over `A*` is quantifier-free definable over `(A*, ≼, (w)_{w ∈ S})`. -/
def QFDefinableWith {A : Type*} (S : Set (List A)) {k : ℕ}
    (R : (Fin k → List A) → Prop) : Prop :=
  ∃ φ : Language.order[[S]].Formula (Fin k), φ.IsQF ∧ ∀ v, R v ↔ RealizeWith S φ v

/-- A `k`-ary relation `R` over `A*` is `Σᵢ`-definable over `(A*, ≼, (w)_{w ∈ S})`. -/
def SigmaDefinableWith {A : Type*} (S : Set (List A)) (i : ℕ) {k : ℕ}
    (R : (Fin k → List A) → Prop) : Prop :=
  ∃ φ : Language.order[[S]].Formula (Fin k), IsSigmaFormula i φ ∧ ∀ v, R v ↔ RealizeWith S φ v

/-- A `k`-ary relation `R` over `A*` is `Πᵢ`-definable over `(A*, ≼, (w)_{w ∈ S})`. -/
def PiDefinableWith {A : Type*} (S : Set (List A)) (i : ℕ) {k : ℕ}
    (R : (Fin k → List A) → Prop) : Prop :=
  ∃ φ : Language.order[[S]].Formula (Fin k), IsPiFormula i φ ∧ ∀ v, R v ↔ RealizeWith S φ v

/-- A `k`-ary relation `R` over `A*` is `Σᵢ`-definable over `(A*, ≼, (w)_{w ∈ A*})` (all words
available as constants). -/
def SigmaDefinable {A : Type*} (i : ℕ) {k : ℕ} (R : (Fin k → List A) → Prop) : Prop :=
  SigmaDefinableWith (Set.univ : Set (List A)) i R

/-- A `k`-ary relation `R` over `A*` is `Σᵢ`-definable over the pure structure `(A*, ≼)`. -/
def SigmaDefinablePure {A : Type*} (i : ℕ) {k : ℕ} (R : (Fin k → List A) → Prop) : Prop :=
  ∃ φ : Language.order.Formula (Fin k), IsSigmaFormula i φ ∧ ∀ v, R v ↔ RealizePure φ v

/-- A `k`-ary relation `R` over `A*` is `Πᵢ`-definable over the pure structure `(A*, ≼)`. -/
def PiDefinablePure {A : Type*} (i : ℕ) {k : ℕ} (R : (Fin k → List A) → Prop) : Prop :=
  ∃ φ : Language.order.Formula (Fin k), IsPiFormula i φ ∧ ∀ v, R v ↔ RealizePure φ v

/-- A unary language `L ⊆ A*` is `Σᵢ`-definable over `(A*, ≼, (w)_{w ∈ S})`. -/
def LangSigmaDefinableWith {A : Type*} (S : Set (List A)) (i : ℕ) (L : Set (List A)) : Prop :=
  SigmaDefinableWith S i (fun v : Fin 1 → List A => v 0 ∈ L)

/-- A unary language `L ⊆ A*` is `Σᵢ`-definable over `(A*, ≼, (w)_{w ∈ A*})`. -/
def LangSigmaDefinable {A : Type*} (i : ℕ) (L : Set (List A)) : Prop :=
  SigmaDefinable i (fun v : Fin 1 → List A => v 0 ∈ L)

/-- A unary language `L ⊆ A*` is `Σᵢ`-definable over `(A*, ≼)`. -/
def LangSigmaDefinablePure {A : Type*} (i : ℕ) (L : Set (List A)) : Prop :=
  SigmaDefinablePure i (fun v : Fin 1 → List A => v 0 ∈ L)

/-! ### Closure and combinator API for definability -/

section Combinators

variable {A : Type*} {S T : Set (List A)} {i j k m : ℕ}

/-- Every formula over `(A*, ≼)` defines an automorphism-invariant relation. -/
theorem realizePure_aut {α : Type*} (φ : Language.order.Formula α) (e : SubwordAut A)
    (v : α → List A) :
    RealizePure φ (fun x => e (v x)) ↔ RealizePure φ v := by
  let _ := subwordOrderStruct A
  exact (subwordAutToOrderEquiv e).toElementaryEmbedding.map_formula φ v

theorem SigmaDefinablePure.autInvariant {R : (Fin k → List A) → Prop}
    (h : SigmaDefinablePure i R) : AutInvariant R := by
  obtain ⟨φ, _, hφ⟩ := h
  intro e v
  rw [hφ v, hφ (fun j => e (v j)), realizePure_aut]

theorem SigmaDefinablePure.toWith (S : Set (List A)) {R : (Fin k → List A) → Prop}
    (h : SigmaDefinablePure i R) : SigmaDefinableWith S i R := by
  obtain ⟨φ, hsig, hφ⟩ := h
  refine ⟨(Language.order.lhomWithConstants S).onFormula φ, hsig.onBoundedFormula _, fun v => ?_⟩
  let _ := subwordOrderStruct A
  rw [hφ v]
  exact (LHom.realize_onFormula (Language.order.lhomWithConstants S) φ).symm

theorem sigmaDefinablePure_iff_with_empty {R : (Fin k → List A) → Prop} :
    SigmaDefinablePure i R ↔ SigmaDefinableWith (∅ : Set (List A)) i R := by
  constructor
  · exact SigmaDefinablePure.toWith ∅
  · rintro ⟨φ, hsig, hφ⟩
    refine ⟨(LEquiv.addEmptyConstants Language.order (∅ : Set (List A))).symm.onFormula φ,
      hsig.onBoundedFormula _, fun v => ?_⟩
    let _ := subwordOrderStruct A
    rw [hφ v]
    exact (LHom.realize_onFormula
      (LEquiv.addEmptyConstants Language.order (∅ : Set (List A))).symm.toLHom φ).symm

theorem SigmaDefinableWith.mono_consts (hST : S ⊆ T) {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S i R) : SigmaDefinableWith T i R := by
  obtain ⟨φ, hsig, hφ⟩ := h
  let g := Language.order.lhomWithConstantsMap (Set.inclusion hST)
  refine ⟨g.onFormula φ, hsig.onBoundedFormula _, fun v => ?_⟩
  let _ := subwordOrderStruct A
  rw [hφ v]
  exact (LHom.realize_onFormula g φ).symm

theorem SigmaDefinableWith.toSigmaDefinable {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S i R) : SigmaDefinable i R :=
  h.mono_consts (Set.subset_univ S)

theorem SigmaDefinableWith.of_le {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S i R) (hij : i ≤ j) : SigmaDefinableWith S j R := by
  obtain ⟨φ, hsig, hφ⟩ := h
  exact ⟨φ, hsig.of_le hij, hφ⟩

theorem SigmaDefinablePure.of_le {R : (Fin k → List A) → Prop}
    (h : SigmaDefinablePure i R) (hij : i ≤ j) : SigmaDefinablePure j R := by
  obtain ⟨φ, hsig, hφ⟩ := h
  exact ⟨φ, hsig.of_le hij, hφ⟩

theorem QFDefinableWith.toSigma {R : (Fin k → List A) → Prop}
    (h : QFDefinableWith S R) (i : ℕ) : SigmaDefinableWith S i R := by
  obtain ⟨φ, hqf, hφ⟩ := h
  exact ⟨φ, IsSigmaFormula.of_isQF_le hqf, hφ⟩

theorem QFDefinableWith.of_iff {R₁ R₂ : (Fin k → List A) → Prop}
    (h : QFDefinableWith S R₁) (heq : ∀ v, R₁ v ↔ R₂ v) : QFDefinableWith S R₂ := by
  obtain ⟨φ, hqf, hφ⟩ := h
  exact ⟨φ, hqf, fun v => (heq v).symm.trans (hφ v)⟩

theorem SigmaDefinableWith.of_iff {R₁ R₂ : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S i R₁) (heq : ∀ v, R₁ v ↔ R₂ v) : SigmaDefinableWith S i R₂ := by
  obtain ⟨φ, hsig, hφ⟩ := h
  exact ⟨φ, hsig, fun v => (heq v).symm.trans (hφ v)⟩

theorem SigmaDefinable.of_iff {R₁ R₂ : (Fin k → List A) → Prop}
    (h : SigmaDefinable i R₁) (heq : ∀ v, R₁ v ↔ R₂ v) : SigmaDefinable i R₂ :=
  SigmaDefinableWith.of_iff h heq

theorem SigmaDefinablePure.of_iff {R₁ R₂ : (Fin k → List A) → Prop}
    (h : SigmaDefinablePure i R₁) (heq : ∀ v, R₁ v ↔ R₂ v) : SigmaDefinablePure i R₂ := by
  obtain ⟨φ, hsig, hφ⟩ := h
  exact ⟨φ, hsig, fun v => (heq v).symm.trans (hφ v)⟩

theorem PiDefinablePure.of_iff {R₁ R₂ : (Fin k → List A) → Prop}
    (h : PiDefinablePure i R₁) (heq : ∀ v, R₁ v ↔ R₂ v) : PiDefinablePure i R₂ := by
  obtain ⟨φ, hpi, hφ⟩ := h
  exact ⟨φ, hpi, fun v => (heq v).symm.trans (hφ v)⟩

theorem QFDefinableWith.const_true : QFDefinableWith S (fun _ : Fin k → List A => True) :=
  ⟨⊤, BoundedFormula.IsQF.top, fun v => by simp [RealizeWith]⟩

theorem QFDefinableWith.const_false : QFDefinableWith S (fun _ : Fin k → List A => False) :=
  ⟨⊥, BoundedFormula.isQF_bot, fun v => by simp [RealizeWith]⟩

theorem QFDefinableWith.not {R : (Fin k → List A) → Prop}
    (h : QFDefinableWith S R) : QFDefinableWith S (fun v => ¬ R v) := by
  obtain ⟨φ, hqf, hφ⟩ := h
  refine ⟨φ.not, hqf.not, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, hφ v]

theorem QFDefinableWith.and {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : QFDefinableWith S R₁) (h₂ : QFDefinableWith S R₂) :
    QFDefinableWith S (fun v => R₁ v ∧ R₂ v) := by
  obtain ⟨φ₁, hq₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hq₂, h₂'⟩ := h₂
  refine ⟨φ₁ ⊓ φ₂, hq₁.inf hq₂, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, h₁' v, h₂' v]

theorem QFDefinableWith.or {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : QFDefinableWith S R₁) (h₂ : QFDefinableWith S R₂) :
    QFDefinableWith S (fun v => R₁ v ∨ R₂ v) := by
  obtain ⟨φ₁, hq₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hq₂, h₂'⟩ := h₂
  refine ⟨φ₁ ⊔ φ₂, hq₁.sup hq₂, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, h₁' v, h₂' v]

/-- Atomic equality `v a = v b` is QF-definable. -/
theorem QFDefinableWith.var_eq (a b : Fin k) :
    QFDefinableWith S (fun v : Fin k → List A => v a = v b) := by
  refine ⟨Term.equal (Term.var a) (Term.var b), (BoundedFormula.IsAtomic.equal _ _).isQF,
    fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, Formula.Realize, Term.equal]

/-- Atomic subword `List.Sublist (v a) (v b)` is QF-definable. -/
theorem QFDefinableWith.var_sublist (a b : Fin k) :
    QFDefinableWith S (fun v : Fin k → List A => List.Sublist (v a) (v b)) := by
  let r : Language.order[[S]].Relations 2 := Sum.inl Language.orderRel.le
  refine ⟨r.formula ![Term.var a, Term.var b],
    (BoundedFormula.IsAtomic.rel r _).isQF, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, Formula.Realize, Relations.formula, Relations.boundedFormula, r]
  rfl

/-- Atomic equality to a constant `v a = c` (`c ∈ S`) is QF-definable. -/
theorem QFDefinableWith.var_eq_const (a : Fin k) (c : S) :
    QFDefinableWith S (fun v : Fin k → List A => v a = (c : List A)) := by
  refine ⟨Term.equal (Term.var a) (Language.order.con c).term,
    (BoundedFormula.IsAtomic.equal _ _).isQF, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, Formula.Realize, Term.equal, Constants.term]
  rfl

/-- Atomic subword with constant on left `List.Sublist c (v a)` (`c ∈ S`) is QF-definable. -/
theorem QFDefinableWith.const_sublist_var (c : S) (a : Fin k) :
    QFDefinableWith S (fun v : Fin k → List A => List.Sublist (c : List A) (v a)) := by
  let r : Language.order[[S]].Relations 2 := Sum.inl Language.orderRel.le
  refine ⟨r.formula ![(Language.order.con c).term, Term.var a],
    (BoundedFormula.IsAtomic.rel r _).isQF, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, Formula.Realize, Relations.formula, Relations.boundedFormula, r,
    Constants.term]
  rfl

/-- Atomic subword with constant on right `List.Sublist (v a) c` (`c ∈ S`) is QF-definable. -/
theorem QFDefinableWith.var_sublist_const (a : Fin k) (c : S) :
    QFDefinableWith S (fun v : Fin k → List A => List.Sublist (v a) (c : List A)) := by
  let r : Language.order[[S]].Relations 2 := Sum.inl Language.orderRel.le
  refine ⟨r.formula ![Term.var a, (Language.order.con c).term],
    (BoundedFormula.IsAtomic.rel r _).isQF, fun v => ?_⟩
  let _ := subwordOrderStruct A
  simp [RealizeWith, Formula.Realize, Relations.formula, Relations.boundedFormula, r,
    Constants.term]
  rfl

theorem SigmaDefinableWith.const_true :
    SigmaDefinableWith S i (fun _ : Fin k → List A => True) :=
  QFDefinableWith.const_true.toSigma i

theorem SigmaDefinableWith.const_false :
    SigmaDefinableWith S i (fun _ : Fin k → List A => False) :=
  QFDefinableWith.const_false.toSigma i

theorem SigmaDefinableWith.var_eq (a b : Fin k) :
    SigmaDefinableWith S i (fun v : Fin k → List A => v a = v b) :=
  (QFDefinableWith.var_eq a b).toSigma i

theorem SigmaDefinableWith.var_ne (a b : Fin k) :
    SigmaDefinableWith S i (fun v : Fin k → List A => v a ≠ v b) :=
  (QFDefinableWith.var_eq a b).not.toSigma i

theorem SigmaDefinableWith.var_sublist (a b : Fin k) :
    SigmaDefinableWith S i (fun v : Fin k → List A => List.Sublist (v a) (v b)) :=
  (QFDefinableWith.var_sublist a b).toSigma i

theorem SigmaDefinableWith.var_not_sublist (a b : Fin k) :
    SigmaDefinableWith S i (fun v : Fin k → List A => ¬ List.Sublist (v a) (v b)) :=
  (QFDefinableWith.var_sublist a b).not.toSigma i

theorem SigmaDefinableWith.var_eq_const (a : Fin k) (c : S) :
    SigmaDefinableWith S i (fun v : Fin k → List A => v a = (c : List A)) :=
  (QFDefinableWith.var_eq_const a c).toSigma i

theorem SigmaDefinableWith.const_sublist_var (c : S) (a : Fin k) :
    SigmaDefinableWith S i (fun v : Fin k → List A => List.Sublist (c : List A) (v a)) :=
  (QFDefinableWith.const_sublist_var c a).toSigma i

theorem SigmaDefinableWith.not_const_sublist_var (c : S) (a : Fin k) :
    SigmaDefinableWith S i (fun v : Fin k → List A => ¬ List.Sublist (c : List A) (v a)) :=
  (QFDefinableWith.const_sublist_var c a).not.toSigma i

theorem SigmaDefinableWith.var_sublist_const (a : Fin k) (c : S) :
    SigmaDefinableWith S i (fun v : Fin k → List A => List.Sublist (v a) (c : List A)) :=
  (QFDefinableWith.var_sublist_const a c).toSigma i

theorem SigmaDefinableWith.not_var_sublist_const (a : Fin k) (c : S) :
    SigmaDefinableWith S i (fun v : Fin k → List A => ¬ List.Sublist (v a) (c : List A)) :=
  (QFDefinableWith.var_sublist_const a c).not.toSigma i

theorem SigmaDefinableWith.and {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : SigmaDefinableWith S i R₁) (h₂ : SigmaDefinableWith S i R₂) :
    SigmaDefinableWith S i (fun v => R₁ v ∧ R₂ v) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ₁, hs₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hs₂, h₂'⟩ := h₂
  obtain ⟨χ, hχ, hr⟩ := exists_sigma_and (M := List A) hs₁ hs₂
  refine ⟨χ, hχ, fun v => ?_⟩
  dsimp only
  rw [h₁' v, h₂' v]
  exact (hr v Fin.elim0).symm

theorem SigmaDefinableWith.or {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : SigmaDefinableWith S i R₁) (h₂ : SigmaDefinableWith S i R₂) :
    SigmaDefinableWith S i (fun v => R₁ v ∨ R₂ v) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ₁, hs₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hs₂, h₂'⟩ := h₂
  obtain ⟨χ, hχ, hr⟩ := exists_sigma_or (M := List A) hs₁ hs₂
  refine ⟨χ, hχ, fun v => ?_⟩
  dsimp only
  rw [h₁' v, h₂' v]
  exact (hr v Fin.elim0).symm

theorem SigmaDefinableWith.finset_all {ι : Type*} (s : Finset ι)
    {P : ι → (Fin k → List A) → Prop}
    (h : ∀ a ∈ s, SigmaDefinableWith S i (P a)) :
    SigmaDefinableWith S i (fun v => ∀ a ∈ s, P a v) := by
  classical
  induction s using Finset.induction with
  | empty => exact SigmaDefinableWith.const_true.of_iff fun _ => by simp
  | @insert a t ha ih =>
    have h₁ := h a (Finset.mem_insert_self a t)
    have h₂ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact (h₁.and h₂).of_iff fun v => by simp

theorem SigmaDefinableWith.finset_any {ι : Type*} (s : Finset ι)
    {P : ι → (Fin k → List A) → Prop}
    (h : ∀ a ∈ s, SigmaDefinableWith S i (P a)) :
    SigmaDefinableWith S i (fun v => ∃ a ∈ s, P a v) := by
  classical
  induction s using Finset.induction with
  | empty => exact SigmaDefinableWith.const_false.of_iff fun _ => by simp
  | @insert a t ha ih =>
    have h₁ := h a (Finset.mem_insert_self a t)
    have h₂ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact (h₁.or h₂).of_iff fun v => by simp

/-- Reindexing free variables preserves `Σᵢ`-definability. -/
theorem SigmaDefinableWith.comp {R : (Fin m → List A) → Prop}
    (h : SigmaDefinableWith S i R) (f : Fin m → Fin k) :
    SigmaDefinableWith S i (fun v => R (v ∘ f)) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hsig, hφ⟩ := h
  refine ⟨Formula.relabel f φ, hsig.relabel _, fun v => ?_⟩
  dsimp only
  rw [hφ (v ∘ f)]
  exact (Formula.realize_relabel (g := f) (φ := φ) (v := v)).symm

/-- Reindexing free variables preserves pure `Σᵢ`-definability. -/
theorem SigmaDefinablePure.comp {R : (Fin m → List A) → Prop}
    (h : SigmaDefinablePure i R) (f : Fin m → Fin k) :
    SigmaDefinablePure i (fun v => R (v ∘ f)) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hsig, hφ⟩ := h
  refine ⟨Formula.relabel f φ, hsig.relabel _, fun v => ?_⟩
  dsimp only
  rw [hφ (v ∘ f)]
  exact (Formula.realize_relabel (g := f) (φ := φ) (v := v)).symm

private theorem realize_relabel_last {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.Formula (Fin (k + 1))) (v : Fin k → M) (w : M) :
    (BoundedFormula.relabel (Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) :
        Fin (k + 1) → Fin k ⊕ Fin 1) φ).Realize v (Fin.snoc default w) ↔
      φ.Realize (Fin.snoc v w) := by
  rw [BoundedFormula.realize_relabel]
  rw [Formula.Realize]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  funext a
  refine Fin.lastCases ?_ ?_ a
  · simp [Fin.snoc]
  · intro j
    simp [Fin.snoc_castSucc]

/-- Existential projection of the last coordinate preserves `Σ_{i+1}`-definability. -/
theorem SigmaDefinableWith.exists_last {R : (Fin (k + 1) → List A) → Prop}
    (h : SigmaDefinableWith S (i + 1) R) :
    SigmaDefinableWith S (i + 1) (fun v : Fin k → List A => ∃ w : List A, R (Fin.snoc v w)) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hsig, hφ⟩ := h
  let g : Fin (k + 1) → Fin k ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j)
  refine ⟨(BoundedFormula.relabel g φ).ex, ExClosure.ex (hsig.relabel g), fun v => ?_⟩
  simp only [RealizeWith, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun w => ?_
  rw [hφ (Fin.snoc v w)]
  exact (realize_relabel_last φ v w).symm

/-- Pure existential projection preserves `Σ_{i+1}`-definability. -/
theorem SigmaDefinablePure.exists_last {R : (Fin (k + 1) → List A) → Prop}
    (h : SigmaDefinablePure (i + 1) R) :
    SigmaDefinablePure (i + 1) (fun v : Fin k → List A => ∃ w : List A, R (Fin.snoc v w)) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hsig, hφ⟩ := h
  let g : Fin (k + 1) → Fin k ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j)
  refine ⟨(BoundedFormula.relabel g φ).ex, ExClosure.ex (hsig.relabel g), fun v => ?_⟩
  simp only [RealizePure, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun w => ?_
  rw [hφ (Fin.snoc v w)]
  exact (realize_relabel_last φ v w).symm

private theorem fin_append_snoc {α : Type*} {k m : ℕ} (v : Fin k → α) (u : Fin m → α) (z : α) :
    Fin.snoc (Fin.append v u) z = Fin.append v (Fin.snoc u z) := by
  funext j
  refine Fin.addCases (m := k) (n := m + 1) ?_ ?_ j
  · intro i
    have hcast : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := by ext; rfl
    rw [hcast, Fin.snoc_castSucc, Fin.append_left, ← hcast, Fin.append_left]
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · have hlast : Fin.natAdd k (Fin.last m) = Fin.last (k.add m) := by ext; rfl
      rw [hlast, Fin.snoc_last, ← hlast, Fin.append_right, Fin.snoc_last]
    · intro r'
      have hcast : Fin.natAdd k r'.castSucc = (Fin.natAdd k r').castSucc := by ext; rfl
      rw [hcast, Fin.snoc_castSucc, Fin.append_right, ← hcast, Fin.append_right, Fin.snoc_castSucc]

/-- Existential projection of `m` trailing coordinates in `Σ_{i+1}` (with constants). -/
theorem SigmaDefinableWith.exists_append {m : ℕ} {R : (Fin (k + m) → List A) → Prop}
    (h : SigmaDefinableWith S (i + 1) R) :
    SigmaDefinableWith S (i + 1)
      (fun v : Fin k → List A => ∃ u : Fin m → List A, R (Fin.append v u)) := by
  induction m generalizing k with
  | zero =>
    refine (h.comp (Fin.cast (Nat.add_zero k).symm)).of_iff fun v => ?_
    constructor
    · intro hv
      refine ⟨Fin.elim0, ?_⟩
      convert hv using 1
      funext j
      simp
    · rintro ⟨u, hu⟩
      convert hu using 1
      funext j
      have hj : j.1 < k := by omega
      symm
      exact Fin.append_left v u ⟨j.1, hj⟩
  | succ m ih =>
    refine (ih h.exists_last).of_iff fun v => ?_
    constructor
    · rintro ⟨u, z, huz⟩
      exact ⟨Fin.snoc u z, by rwa [← fin_append_snoc]⟩
    · rintro ⟨u, hu⟩
      refine ⟨Fin.init u, u (Fin.last m), ?_⟩
      rwa [fin_append_snoc, Fin.snoc_init_self]

/-- Pure existential projection of `m` trailing coordinates in `Σ_{i+1}`. -/
theorem SigmaDefinablePure.exists_append {m : ℕ} {R : (Fin (k + m) → List A) → Prop}
    (h : SigmaDefinablePure (i + 1) R) :
    SigmaDefinablePure (i + 1)
      (fun v : Fin k → List A => ∃ u : Fin m → List A, R (Fin.append v u)) := by
  induction m generalizing k with
  | zero =>
    refine (h.comp (Fin.cast (Nat.add_zero k).symm)).of_iff fun v => ?_
    constructor
    · intro hv
      refine ⟨Fin.elim0, ?_⟩
      convert hv using 1
      funext j
      simp
    · rintro ⟨u, hu⟩
      convert hu using 1
      funext j
      have hj : j.1 < k := by omega
      symm
      exact Fin.append_left v u ⟨j.1, hj⟩
  | succ m ih =>
    refine (ih h.exists_last).of_iff fun v => ?_
    constructor
    · rintro ⟨u, z, huz⟩
      exact ⟨Fin.snoc u z, by rwa [← fin_append_snoc]⟩
    · rintro ⟨u, hu⟩
      refine ⟨Fin.init u, u (Fin.last m), ?_⟩
      rwa [fin_append_snoc, Fin.snoc_init_self]

/-- Negating a `Σᵢ`-definable relation yields a `Πᵢ`-definable relation. -/
theorem SigmaDefinableWith.not_pi {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S i R) : PiDefinableWith S i (fun v => ¬ R v) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hsig, hφ⟩ := h
  obtain ⟨ψ, hpi, hψ⟩ := exists_pi_not_of_sigma (M := List A) hsig
  refine ⟨ψ, hpi, fun v => ?_⟩
  dsimp only
  rw [hφ v]
  exact (hψ v Fin.elim0).symm

/-- Every `Πᵢ`-definable relation is `Σ_{i+1}`-definable. -/
theorem PiDefinableWith.toSigmaSucc {R : (Fin k → List A) → Prop}
    (h : PiDefinableWith S i R) : SigmaDefinableWith S (i + 1) R := by
  obtain ⟨φ, hpi, hφ⟩ := h
  exact ⟨φ, ExClosure.base hpi, hφ⟩

/-- Existential projection of the complement of a `Σᵢ`-definable relation is `Σ_{i+1}`-definable. -/
theorem SigmaDefinableWith.exists_not {R : (Fin (k + 1) → List A) → Prop}
    (h : SigmaDefinableWith S i R) :
    SigmaDefinableWith S (i + 1) (fun v : Fin k → List A => ∃ w : List A, ¬ R (Fin.snoc v w)) :=
  h.not_pi.toSigmaSucc.exists_last

/-- Pure `∧` closure for `Σᵢ`-definability. -/
theorem SigmaDefinablePure.and {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : SigmaDefinablePure i R₁) (h₂ : SigmaDefinablePure i R₂) :
    SigmaDefinablePure i (fun v => R₁ v ∧ R₂ v) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ₁, hs₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hs₂, h₂'⟩ := h₂
  obtain ⟨χ, hχ, hr⟩ := exists_sigma_and (M := List A) hs₁ hs₂
  refine ⟨χ, hχ, fun v => ?_⟩
  dsimp only
  rw [h₁' v, h₂' v]
  exact (hr v Fin.elim0).symm

/-- Pure `∨` closure for `Σᵢ`-definability. -/
theorem SigmaDefinablePure.or {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : SigmaDefinablePure i R₁) (h₂ : SigmaDefinablePure i R₂) :
    SigmaDefinablePure i (fun v => R₁ v ∨ R₂ v) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ₁, hs₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hs₂, h₂'⟩ := h₂
  obtain ⟨χ, hχ, hr⟩ := exists_sigma_or (M := List A) hs₁ hs₂
  refine ⟨χ, hχ, fun v => ?_⟩
  dsimp only
  rw [h₁' v, h₂' v]
  exact (hr v Fin.elim0).symm

/-- Pure `Πᵢ` conjunction closure. -/
theorem PiDefinablePure.and {R₁ R₂ : (Fin k → List A) → Prop}
    (h₁ : PiDefinablePure i R₁) (h₂ : PiDefinablePure i R₂) :
    PiDefinablePure i (fun v => R₁ v ∧ R₂ v) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ₁, hp₁, h₁'⟩ := h₁
  obtain ⟨φ₂, hp₂, h₂'⟩ := h₂
  obtain ⟨χ, hχ, hr⟩ := exists_pi_and (M := List A) hp₁ hp₂
  refine ⟨χ, hχ, fun v => ?_⟩
  dsimp only
  rw [h₁' v, h₂' v]
  exact (hr v Fin.elim0).symm

/-- Pure `Πᵢ` finite conjunction closure. -/
theorem PiDefinablePure.finset_all {ι : Type*} (s : Finset ι)
    {P : ι → (Fin k → List A) → Prop}
    (h : ∀ a ∈ s, PiDefinablePure i (P a)) :
    PiDefinablePure i (fun v => ∀ a ∈ s, P a v) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨⊤, IsPiFormula.of_isQF_le BoundedFormula.IsQF.top, fun v => ?_⟩
    simp [RealizePure]
  | @insert a t ha ih =>
    have h₁ := h a (Finset.mem_insert_self a t)
    have h₂ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact (PiDefinablePure.and h₁ h₂).of_iff fun v => by simp

/-- Pure universal quantification over the last coordinate preserves `Π_{i+1}`-definability. -/
theorem PiDefinablePure.forall_last {R : (Fin (k + 1) → List A) → Prop}
    (h : PiDefinablePure (i + 1) R) :
    PiDefinablePure (i + 1) (fun v : Fin k → List A => ∀ w : List A, R (Fin.snoc v w)) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hpi, hφ⟩ := h
  let g : Fin (k + 1) → Fin k ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j)
  refine ⟨(BoundedFormula.relabel g φ).all, AllClosure.all (hpi.relabel g), fun v => ?_⟩
  simp only [RealizePure, Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun w => ?_
  rw [hφ (Fin.snoc v w)]
  exact (realize_relabel_last φ v w).symm

/-- Every pure `Πᵢ`-definable relation is pure `Σ_{i+1}`-definable. -/
theorem PiDefinablePure.toSigmaSucc {R : (Fin k → List A) → Prop}
    (h : PiDefinablePure i R) : SigmaDefinablePure (i + 1) R := by
  obtain ⟨φ, hpi, hφ⟩ := h
  exact ⟨φ, ExClosure.base hpi, hφ⟩

/-- Pure QF atoms for `PiDefinablePure`. -/
theorem PiDefinablePure.of_qf_with_empty {R : (Fin k → List A) → Prop}
    (h : QFDefinableWith (∅ : Set (List A)) R) : PiDefinablePure i R := by
  obtain ⟨φ, hqf, hφ⟩ := h
  let g := (LEquiv.addEmptyConstants Language.order (∅ : Set (List A))).symm.toLHom
  refine ⟨g.onFormula φ, IsPiFormula.of_isQF_le (isQF_onBoundedFormula g hqf), fun v => ?_⟩
  let _ := subwordOrderStruct A
  rw [hφ v]
  exact (LHom.realize_onFormula g φ).symm

/-- Substituting definable constants: if `R` is `Σ_{i+1}`-definable using constants from `S`, and
every word in `S` is `Σ_{i+1}`-definable (as a singleton) using constants from `T`, then `R` is
`Σ_{i+1}`-definable using constants from `T`. -/
theorem SigmaDefinableWith.subst_constants {R : (Fin k → List A) → Prop}
    (hR : SigmaDefinableWith S (i + 1) R)
    (hS : ∀ c ∈ S, SigmaDefinableWith T (i + 1) (fun v : Fin 1 → List A => v 0 = c)) :
    SigmaDefinableWith T (i + 1) R := by
  obtain ⟨φ, hsig, hφ⟩ := hR
  obtain ⟨cs, ψ, hψsig, hψ⟩ := exists_pure_formula_of_withConstants φ hsig
  have hPure : SigmaDefinableWith T (i + 1)
      (fun v : Fin (k + cs.length) → List A => RealizePure ψ v) :=
    SigmaDefinablePure.toWith T ⟨ψ, hψsig, fun _ => Iff.rfl⟩
  have hConsts : SigmaDefinableWith T (i + 1)
      (fun v : Fin (k + cs.length) → List A =>
        ∀ j ∈ (Finset.univ : Finset (Fin cs.length)),
          v (Fin.natAdd k j) = (cs.get j : List A)) := by
    refine SigmaDefinableWith.finset_all Finset.univ fun j _ => ?_
    exact (hS (cs.get j).1 (cs.get j).2).comp (fun _ => Fin.natAdd k j)
  refine (hPure.and hConsts).exists_append.of_iff fun v => ⟨?_, ?_⟩
  · rintro ⟨u, huPure, huEq⟩
    have hu : u = fun j : Fin cs.length => (cs.get j : List A) :=
      funext fun j => by simpa [Fin.append_right] using huEq j (Finset.mem_univ j)
    rwa [hφ v, hψ v, ← hu]
  · intro hv
    exact ⟨fun j : Fin cs.length => (cs.get j : List A), (hψ v).mp ((hφ v).mp hv),
      fun j _ => by simp [Fin.append_right]⟩

/-- Any finite set of `k`-tuples is `Σ₀`-definable (hence `Σᵢ`-definable) when all coordinates
appear in `S`. -/
theorem SigmaDefinableWith.of_finset {s : Finset (Fin k → List A)}
    (hs : ∀ t ∈ s, ∀ j : Fin k, t j ∈ S) :
    SigmaDefinableWith S i (fun v => v ∈ s) := by
  have h := SigmaDefinableWith.finset_any (S := S) (i := i) s
    (P := fun t v => ∀ j ∈ (Finset.univ : Finset (Fin k)), v j = t j) fun t ht =>
      SigmaDefinableWith.finset_all Finset.univ fun j _ =>
        SigmaDefinableWith.var_eq_const j ⟨t j, hs t ht j⟩
  refine h.of_iff fun v => ⟨fun ⟨t, ht, hvt⟩ => ?_, fun hv => ⟨v, hv, fun _ _ => rfl⟩⟩
  have : v = t := funext fun j => hvt j (Finset.mem_univ j)
  simpa [this] using ht

/-- A `Σ₀`-definable relation over constants `S` is QF-definable over `S`. -/
theorem SigmaDefinableWith.toQF_zero {S : Set (List A)} {k : ℕ} {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S 0 R) : QFDefinableWith S R :=
  let ⟨φ, hsig, hφ⟩ := h; ⟨φ, isSigmaFormula_zero_iff.mp hsig, hφ⟩

/-- Unpacking a `Σᵢ`-definable relation over constants `S` into its witnessing formula. -/
theorem SigmaDefinableWith.exists_formula {S : Set (List A)} {i k : ℕ}
    {R : (Fin k → List A) → Prop} (h : SigmaDefinableWith S i R) :
    ∃ φ : (Language.order[[S]]).Formula (Fin k),
      IsSigmaFormula i φ ∧ ∀ v, R v ↔ RealizeWith S φ v := h

/-- Unpacking a `Πᵢ`-definable relation over constants `S` into its witnessing formula. -/
theorem PiDefinableWith.exists_formula {S : Set (List A)} {i k : ℕ}
    {R : (Fin k → List A) → Prop} (h : PiDefinableWith S i R) :
    ∃ φ : (Language.order[[S]]).Formula (Fin k),
      IsPiFormula i φ ∧ ∀ v, R v ↔ RealizeWith S φ v := h

theorem sigmaDefinable_iff {i k : ℕ} {R : (Fin k → List A) → Prop} :
    SigmaDefinable i R ↔ SigmaDefinableWith (Set.univ : Set (List A)) i R := Iff.rfl

theorem langSigmaDefinableWith_iff {S : Set (List A)} {i : ℕ} {L : Set (List A)} :
    LangSigmaDefinableWith S i L ↔ SigmaDefinableWith S i (fun v : Fin 1 → List A => v 0 ∈ L) :=
  Iff.rfl

theorem langSigmaDefinable_iff {i : ℕ} {L : Set (List A)} :
    LangSigmaDefinable i L ↔ SigmaDefinable i (fun v : Fin 1 → List A => v 0 ∈ L) := Iff.rfl

theorem langSigmaDefinablePure_iff {i : ℕ} {L : Set (List A)} :
    LangSigmaDefinablePure i L ↔ SigmaDefinablePure i (fun v : Fin 1 → List A => v 0 ∈ L) := Iff.rfl

theorem SigmaDefinablePure.of_formula {i k : ℕ} {R : (Fin k → List A) → Prop}
    (φ : Language.order.Formula (Fin k)) (hsig : IsSigmaFormula i φ)
    (hφ : ∀ v, R v ↔ RealizePure φ v) : SigmaDefinablePure i R := ⟨φ, hsig, hφ⟩

/-- Pure `Σᵢ` finite conjunction closure. -/
theorem SigmaDefinablePure.finset_all {ι : Type*} (s : Finset ι)
    {P : ι → (Fin k → List A) → Prop}
    (h : ∀ a ∈ s, SigmaDefinablePure i (P a)) :
    SigmaDefinablePure i (fun v => ∀ a ∈ s, P a v) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨⊤, IsSigmaFormula.of_isQF_le BoundedFormula.IsQF.top,
    fun v => by simp [RealizePure]⟩
  | @insert a t ha ih =>
    exact (SigmaDefinablePure.and (h a (Finset.mem_insert_self a t))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).of_iff fun v => by simp

/-- Pure `Πᵢ` pullback along an index reindexing map `f : Fin m → Fin k`. -/
theorem PiDefinablePure.comp {R : (Fin m → List A) → Prop}
    (h : PiDefinablePure i R) (f : Fin m → Fin k) :
    PiDefinablePure i (fun v : Fin k → List A => R (v ∘ f)) := by
  let _ := subwordOrderStruct A
  obtain ⟨φ, hpi, hφ⟩ := h
  refine ⟨φ.relabel f, hpi.relabel (Sum.inl ∘ f), fun v => ?_⟩
  dsimp only; rw [hφ (v ∘ f)]; exact (Formula.realize_relabel (g := f) (φ := φ) (v := v)).symm

/-- Unpacking a pure `Σᵢ`-definable relation into its witnessing formula. -/
theorem SigmaDefinablePure.exists_formula {i k : ℕ} {R : (Fin k → List A) → Prop}
    (h : SigmaDefinablePure i R) :
    ∃ φ : Language.order.Formula (Fin k), IsSigmaFormula i φ ∧ ∀ v, R v ↔ RealizePure φ v := h

/-- Unpacking a pure `Πᵢ`-definable relation into its witnessing formula. -/
theorem PiDefinablePure.exists_formula {i k : ℕ} {R : (Fin k → List A) → Prop}
    (h : PiDefinablePure i R) :
    ∃ φ : Language.order.Formula (Fin k), IsPiFormula i φ ∧ ∀ v, R v ↔ RealizePure φ v := h

/-- If a constant set `S` is closed under word reversal, then `Σ_{i+1}`-definability over `S`
is closed under reversing all arguments. -/
theorem SigmaDefinableWith.reverse_args {S : Set (List A)}
    (hS : ∀ w ∈ S, w.reverse ∈ S) {i k : ℕ} {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith S (i + 1) R) :
    SigmaDefinableWith S (i + 1) (fun v => R (fun j => (v j).reverse)) := by
  obtain ⟨φ, hsig, hφ⟩ := h
  obtain ⟨cs, ψ, hψsig, hψ⟩ := exists_pure_formula_of_withConstants φ hsig
  have hPure : SigmaDefinableWith S (i + 1)
      (fun v : Fin (k + cs.length) → List A => RealizePure ψ v) :=
    SigmaDefinablePure.toWith S ⟨ψ, hψsig, fun _ => Iff.rfl⟩
  have hConsts : SigmaDefinableWith S (i + 1)
      (fun v : Fin (k + cs.length) → List A =>
        ∀ j ∈ (Finset.univ : Finset (Fin cs.length)),
          v (Fin.natAdd k j) = (cs.get j : List A).reverse) := by
    refine SigmaDefinableWith.finset_all Finset.univ fun j _ => ?_
    exact SigmaDefinableWith.var_eq_const (Fin.natAdd k j)
      ⟨(cs.get j : List A).reverse, hS _ (cs.get j).2⟩
  refine (SigmaDefinableWith.exists_append (hPure.and hConsts)).of_iff fun v => ?_
  have hrev_app : ∀ (v : Fin k → List A),
      RealizePure ψ (Fin.append v (fun j : Fin cs.length => (cs.get j : List A).reverse)) ↔
        RealizePure ψ (Fin.append (fun j => (v j).reverse)
          (fun j : Fin cs.length => (cs.get j : List A))) := by
    intro v
    have h1 := realizePure_aut ψ (subwordAutReverse A)
      (Fin.append v (fun j : Fin cs.length => (cs.get j : List A).reverse))
    rw [← h1]
    refine iff_of_eq (congrArg (RealizePure ψ) (funext fun x => ?_))
    refine Fin.addCases ?_ ?_ x
    · intro j; simp [subwordAutReverse, Fin.append_left]
    · intro j; simp [subwordAutReverse, Fin.append_right]
  constructor
  · rintro ⟨u, huPure, huEq⟩
    have hu : u = fun j : Fin cs.length => (cs.get j : List A).reverse :=
      funext fun j => by simpa [Fin.append_right] using huEq j (Finset.mem_univ j)
    rw [hu, hrev_app, ← hψ, ← hφ] at huPure
    exact huPure
  · intro hv
    refine ⟨fun j : Fin cs.length => (cs.get j : List A).reverse, ?_, fun j _ => by
      simp [Fin.append_right]⟩
    rw [hrev_app, ← hψ, ← hφ]
    exact hv

end Combinators

end Papers.arxiv_2210_15642
