/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.FixedPoint

/-!
# Simultaneous Inflationary Fixed Points (`MultiIFP`) and Basic Combinators

This module defines simultaneous inflationary first-order fixed-point systems (`MultiIFP`), proves
finite-structure convergence, and develops first-order substitution/quantifier combinators and the
basic `MultiIFP` combinators (`ofFO`, `neg`, `conj`, `ex`).

Lockstep entry-order unnesting for nested `LFP` binders and the compilation `FO(LFP) ⊆ MultiIFP`
are proved in `Papers.arxiv_2209_04837.MultiIFPLFP`. Stage 2 (`MultiIFP ⊆ DATALOG^r` via
Gurevich–Shelah Stage Comparison) and Theorem 2 are proved in
`Papers.arxiv_2209_04837.FixedPointCollapse`.

## Main definitions

* `Papers.arxiv_2209_04837.substFree`, `substRels`, `foAlls`, `foAllFin`, `foExFin`,
  `foConjList`: first-order formula combinators.
* `Papers.arxiv_2209_04837.addRelList`, `addRelListStruct`: language extension by an
  `Operator.RelVar` context.
* `Papers.arxiv_2209_04837.MultiIFP`: simultaneous inflationary FO fixed-point system with
  FO post-formula.
* `Papers.arxiv_2209_04837.MultiIFP.stage`, `MultiIFP.fixpoint`, `MultiIFP.Realize`:
  inflationary stage semantics.

## Main results

* `Papers.arxiv_2209_04837.MultiIFP.stage_eq_fixpoint_of_finite`: finite-structure convergence.
* `Papers.arxiv_2209_04837.realize_multiIFP_ofFO`, `realize_multiIFP_neg`,
  `realize_multiIFP_conj`, `realize_multiIFP_ex`: closure under FO, negation, conjunction, and
  existential quantification.
-/

public section

universe u v w

open FirstOrder Language Cslib.Logic.FO

namespace Papers.arxiv_2209_04837

/-! ### Part 1: First-Order Formula Substitution and Quantifier Combinators -/

section FOCombinators

/-- Substitute free variables `γ` of a `BoundedFormula` by terms over `δ ⊕ Fin n`, shifting the
`m` inner bound variables above `Fin n`. -/
@[expose] def substFree {L : Language.{u, v}} {γ δ : Type} {n : ℕ}
    (σ : γ → L.Term (δ ⊕ Fin n)) :
    {m : ℕ} → L.BoundedFormula γ m → L.BoundedFormula δ (n + m)
  | _, .falsum => .falsum
  | m, .equal t₁ t₂ =>
      let subT : L.Term (γ ⊕ Fin m) → L.Term (δ ⊕ Fin (n + m)) := fun t =>
        t.subst (Sum.elim (fun g => (σ g).relabel (Sum.map id (Fin.castAdd m)))
          (fun j => .var (.inr (Fin.natAdd n j))))
      .equal (subT t₁) (subT t₂)
  | m, .rel r ts =>
      let subT : L.Term (γ ⊕ Fin m) → L.Term (δ ⊕ Fin (n + m)) := fun t =>
        t.subst (Sum.elim (fun g => (σ g).relabel (Sum.map id (Fin.castAdd m)))
          (fun j => .var (.inr (Fin.natAdd n j))))
      .rel r (fun j => subT (ts j))
  | _, .imp φ₁ φ₂ => .imp (substFree σ φ₁) (substFree σ φ₂)
  | _, .all φ => .all (substFree σ φ)

private theorem realize_subT {L : Language.{u, v}} {γ δ : Type} {n m : ℕ}
    {M : Type w} [L.Structure M] (σ : γ → L.Term (δ ⊕ Fin n))
    (v : δ → M) (xs : Fin n → M) (ys : Fin m → M) (t : L.Term (γ ⊕ Fin m)) :
    (t.subst (Sum.elim (fun g => (σ g).relabel (Sum.map id (Fin.castAdd m)))
      (fun j => .var (.inr (Fin.natAdd n j))))).realize (Sum.elim v (Fin.append xs ys)) =
      t.realize (Sum.elim (fun g => (σ g).realize (Sum.elim v xs)) ys) := by
  rw [Term.realize_subst]
  congr 1; funext x
  cases x with
  | inl g =>
      simp only [Sum.elim_inl, Term.realize_relabel]
      congr 1; funext a
      cases a with
      | inl d => rfl
      | inr i => simp [Fin.append_left]
  | inr j => simp [Fin.append_right]

theorem realize_substFree {L : Language.{u, v}} {γ δ : Type} {n : ℕ}
    {M : Type w} [L.Structure M] (σ : γ → L.Term (δ ⊕ Fin n))
    (v : δ → M) (xs : Fin n → M) :
    {m : ℕ} → (φ : L.BoundedFormula γ m) → (ys : Fin m → M) →
    (substFree σ φ).Realize v (Fin.append xs ys) ↔
      φ.Realize (fun g => (σ g).realize (Sum.elim v xs)) ys
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, ys => by
      simp only [substFree, BoundedFormula.Realize, realize_subT]
  | _, .rel r ts, ys => by
      simp only [substFree, BoundedFormula.Realize, realize_subT]
  | _, .imp φ₁ φ₂, ys => by
      simp only [substFree, BoundedFormula.Realize,
        realize_substFree σ v xs φ₁ ys, realize_substFree σ v xs φ₂ ys]
  | m, .all φ, ys => by
      simp only [substFree, BoundedFormula.Realize]
      refine forall_congr' fun x => ?_
      have hsnoc : Fin.snoc (Fin.append xs ys) x = Fin.append xs (Fin.snoc ys x) := by
        funext i
        refine Fin.addCases (m := n) (n := m + 1) (fun a => ?_) (fun b => ?_) i
        · have h : Fin.castAdd (m + 1) a = (Fin.castAdd m a).castSucc := Fin.ext rfl
          rw [Fin.append_left, h, Fin.snoc_castSucc, Fin.append_left]
        · rw [Fin.append_right]
          refine Fin.lastCases ?_ (fun q => ?_) b
          · have h : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := Fin.ext rfl
            rw [h, Fin.snoc_last]
            exact Fin.snoc_last (α := fun _ => M) x (Fin.append xs ys)
          · have h : Fin.natAdd n q.castSucc = (Fin.natAdd n q).castSucc := Fin.ext rfl
            rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right]
      rw [hsnoc]
      exact realize_substFree σ v xs φ (Fin.snoc ys x)

/-- Substitute every relation symbol of `L₁` by an `L₂`-formula `relDef r : L₂.Formula (β ⊕ Fin l)`
(capturing ambient free variables `β`), assuming `L₁` and `L₂` share function symbols via
`castFun`. -/
@[expose] def substRels {L₁ L₂ : Language.{u, v}} {α β : Type}
    (castFun : ∀ n, L₁.Functions n → L₂.Functions n)
    (relDef : ∀ {l}, L₁.Relations l → L₂.Formula (β ⊕ Fin l)) :
    {n : ℕ} → L₁.BoundedFormula α n → L₂.BoundedFormula (β ⊕ α) n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
      let liftT : L₁.Term (α ⊕ Fin n) → L₂.Term ((β ⊕ α) ⊕ Fin n) :=
        fun t => (castTerm castFun t).relabel (Sum.map Sum.inr id)
      .equal (liftT t₁) (liftT t₂)
  | n, .rel r args =>
      let liftT : L₁.Term (α ⊕ Fin n) → L₂.Term ((β ⊕ α) ⊕ Fin n) :=
        fun t => (castTerm castFun t).relabel (Sum.map Sum.inr id)
      substFree (n := n) (m := 0)
        (Sum.elim (fun b => .var (.inl (.inl b))) (fun j => liftT (args j))) (relDef r)
  | _, .imp φ₁ φ₂ => .imp (substRels castFun relDef φ₁) (substRels castFun relDef φ₂)
  | _, .all φ => .all (substRels castFun relDef φ)

theorem realize_substRels {L₁ L₂ : Language.{u, v}} {α β : Type} {M : Type w}
    [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    (castFun : ∀ n, L₁.Functions n → L₂.Functions n)
    (hfun : ∀ {n} (f : L₁.Functions n) (xs : Fin n → M),
      @Structure.funMap L₁ M inst₁ n f xs = @Structure.funMap L₂ M inst₂ n (castFun n f) xs)
    (relDef : ∀ {l}, L₁.Relations l → L₂.Formula (β ⊕ Fin l))
    (vβ : β → M)
    (hrel : ∀ {l} (r : L₁.Relations l) (xs : Fin l → M),
      @Formula.Realize L₂ M inst₂ _ (relDef r) (Sum.elim vβ xs) ↔
        @Structure.RelMap L₁ M inst₁ l r xs)
    (vα : α → M) :
    {n : ℕ} → (φ : L₁.BoundedFormula α n) → (xs : Fin n → M) →
    @BoundedFormula.Realize L₂ M inst₂ _ _ (substRels castFun relDef φ) (Sum.elim vβ vα) xs ↔
      @BoundedFormula.Realize L₁ M inst₁ _ _ φ vα xs
  | _, .falsum, _ => Iff.rfl
  | n, .equal t₁ t₂, xs => by
      simp only [substRels, BoundedFormula.Realize, Term.realize_relabel,
        realize_castTerm castFun hfun]
      have harg : Sum.elim (Sum.elim vβ vα) xs ∘ Sum.map Sum.inr id = Sum.elim vα xs := by
        funext x; cases x <;> rfl
      rw [harg]
  | n, .rel (l := l) r args, xs => by
      simp only [substRels]
      have happ : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs :=
        funext fun i => Fin.append_left xs Fin.elim0 i
      have h1 := @realize_substFree L₂ (β ⊕ Fin l) (β ⊕ α) n M inst₂
        (Sum.elim (fun b => .var (.inl (.inl b)))
          (fun j => (castTerm castFun (args j)).relabel (Sum.map Sum.inr id)))
        (Sum.elim vβ vα) xs 0 (relDef r) Fin.elim0
      rw [happ] at h1
      refine h1.trans ?_
      have harg : Sum.elim (Sum.elim vβ vα) xs ∘ Sum.map Sum.inr id = Sum.elim vα xs := by
        funext x; cases x <;> rfl
      have hσ : (fun g => @Term.realize L₂ M inst₂ _ (Sum.elim (Sum.elim vβ vα) xs)
          (Sum.elim (fun b => .var (.inl (.inl b)))
            (fun j => (castTerm castFun (args j)).relabel (Sum.map Sum.inr id)) g)) =
          Sum.elim vβ (fun j => @Term.realize L₁ M inst₁ _ (Sum.elim vα xs) (args j)) := by
        funext g
        cases g with
        | inl b => rfl
        | inr j =>
            simp only [Sum.elim_inr, Term.realize_relabel, realize_castTerm castFun hfun, harg]
      rw [hσ]
      have h0 : (Fin.elim0 : Fin 0 → M) = default := Subsingleton.elim _ _
      rw [h0]
      exact hrel r _
  | _, .imp φ₁ φ₂, xs => by
      simp only [substRels, BoundedFormula.Realize,
        realize_substRels castFun hfun relDef vβ hrel vα φ₁ xs,
        realize_substRels castFun hfun relDef vβ hrel vα φ₂ xs]
  | _, .all φ, xs => by
      simp only [substRels, BoundedFormula.Realize]
      exact forall_congr' fun x =>
        realize_substRels castFun hfun relDef vβ hrel vα φ (Fin.snoc xs x)

/-- Close all `n` bound variables of a `BoundedFormula` with universal quantifiers. -/
@[expose] def foAlls {L : Language.{u, v}} {α : Type} :
    {n : ℕ} → L.BoundedFormula α n → L.Formula α
  | 0, φ => φ
  | _ + 1, φ => foAlls φ.all

theorem realize_foAlls {L : Language.{u, v}} {α : Type} {M : Type w} [L.Structure M] :
    {n : ℕ} → (φ : L.BoundedFormula α n) → (v : α → M) →
    (foAlls φ).Realize v ↔ ∀ xs : Fin n → M, φ.Realize v xs
  | 0, φ, v => by
      simp only [foAlls, Formula.Realize]
      constructor
      · intro h xs; convert h
      · intro h; exact h default
  | n + 1, φ, v => by
      rw [foAlls, realize_foAlls φ.all v]
      simp only [BoundedFormula.Realize]
      constructor
      · intro h xs
        have := h (Fin.init xs) (xs (Fin.last n))
        rwa [Fin.snoc_init_self] at this
      · intro h xs x; exact h (Fin.snoc xs x)

/-- Bind a `Fin k` block of variables universally in a `Formula (α ⊕ Fin k)`. -/
@[expose] def foAllFin {L : Language.{u, v}} {α : Type} (k : ℕ)
    (φ : L.Formula (α ⊕ Fin k)) : L.Formula α :=
  foAlls (substFree (n := k) (m := 0)
    (Sum.elim (fun a => .var (.inl a)) (fun j => .var (.inr j))) φ)

theorem realize_foAllFin {L : Language.{u, v}} {α : Type} {M : Type w} [L.Structure M]
    (k : ℕ) (φ : L.Formula (α ⊕ Fin k)) (v : α → M) :
    (foAllFin k φ).Realize v ↔ ∀ xs : Fin k → M, φ.Realize (Sum.elim v xs) := by
  rw [foAllFin, realize_foAlls]
  refine forall_congr' fun xs => ?_
  have happ : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs :=
    funext fun i => Fin.append_left xs Fin.elim0 i
  have h := realize_substFree (L := L) (n := k)
    (Sum.elim (fun a : α => Term.var (.inl a)) (fun j : Fin k => Term.var (.inr j)))
    v xs φ Fin.elim0
  rw [happ] at h
  refine h.trans ?_
  have hσ : (fun g : α ⊕ Fin k =>
      (Sum.elim (fun a => Term.var (L := L) (.inl a))
        (fun j => Term.var (L := L) (.inr j)) g).realize (Sum.elim v xs)) = Sum.elim v xs := by
    funext g; cases g <;> rfl
  rw [hσ]
  have h0 : (Fin.elim0 : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h0]; rfl

/-- Bind a `Fin k` block of variables existentially in a `Formula (α ⊕ Fin k)`. -/
@[expose] def foExFin {L : Language.{u, v}} {α : Type} (k : ℕ)
    (φ : L.Formula (α ⊕ Fin k)) : L.Formula α :=
  ∼(foAllFin k (∼φ))

theorem realize_foExFin {L : Language.{u, v}} {α : Type} {M : Type w} [L.Structure M]
    (k : ℕ) (φ : L.Formula (α ⊕ Fin k)) (v : α → M) :
    (foExFin k φ).Realize v ↔ ∃ xs : Fin k → M, φ.Realize (Sum.elim v xs) := by
  simp only [foExFin, Formula.realize_not, realize_foAllFin, not_forall, not_not]

/-- Finite conjunction of a list of first-order formulas. -/
@[expose] def foConjList {L : Language.{u, v}} {α : Type} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: φs => φ ⊓ foConjList φs

theorem realize_foConjList {L : Language.{u, v}} {α : Type} {M : Type w} [L.Structure M]
    (φs : List (L.Formula α)) (v : α → M) :
    (foConjList φs).Realize v ↔ ∀ φ ∈ φs, φ.Realize v := by
  induction φs with
  | nil => simp [foConjList]
  | cons φ φs ih => simp [foConjList, ih]

end FOCombinators

/-! ### Part 2: Extending a Language by a Relation Context `Γ : List ℕ` -/

section RelListLang

/-- Extend a language `L` by relation symbols for every `Operator.RelVar Γ k`. -/
@[expose] def addRelList (L : Language.{u, v}) (Γ : List ℕ) : Language.{u, v} where
  Functions k := L.Functions k
  Relations k := L.Relations k ⊕ ULift.{v} (Operator.RelVar Γ k)

/-- Structure expansion of `M` by `ρ : Operator.RelEnv Γ M`. -/
@[expose, instance_reducible] def addRelListStruct {L : Language.{u, v}} {Γ : List ℕ}
    (M : Type w) [inst : L.Structure M] (ρ : Operator.RelEnv Γ M) :
    (addRelList L Γ).Structure M where
  funMap f xs := @Structure.funMap L M inst _ f xs
  RelMap
    | .inl r, xs => @Structure.RelMap L M inst _ r xs
    | .inr ⟨r⟩, xs => xs ∈ ρ r

/-- Inclusion `L →ᴸ addRelList L Γ`. -/
@[expose] def addRelListInl (L : Language.{u, v}) (Γ : List ℕ) : L →ᴸ addRelList L Γ where
  onFunction _ f := f
  onRelation _ r := .inl r

theorem addRelListInl_isExpansionOn {L : Language.{u, v}} {Γ : List ℕ}
    (M : Type w) [inst : L.Structure M] (ρ : Operator.RelEnv Γ M) :
    @LHom.IsExpansionOn _ _ (addRelListInl L Γ) M inst (addRelListStruct M ρ) :=
  @LHom.IsExpansionOn.mk _ _ (addRelListInl L Γ) M inst (addRelListStruct M ρ)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Projection `addRelList L [] →ᴸ L` eliminating the empty relation context. -/
@[expose] def addRelListNilHom (L : Language.{u, v}) : addRelList L [] →ᴸ L where
  onFunction _ f := f
  onRelation _
    | .inl r => r
    | .inr ⟨r⟩ => nomatch r

theorem addRelListNilHom_isExpansionOn {L : Language.{u, v}}
    (M : Type w) [inst : L.Structure M] (ρ : Operator.RelEnv [] M) :
    @LHom.IsExpansionOn _ _ (addRelListNilHom L) M (addRelListStruct M ρ) inst := by
  refine @LHom.IsExpansionOn.mk _ _ (addRelListNilHom L) M (addRelListStruct M ρ) inst
    (fun _ _ => rfl) (fun r _ => ?_)
  cases r with
  | inl _ => rfl
  | inr r => rcases r with ⟨r⟩; exact nomatch r

end RelListLang

/-! ### Part 3: Simultaneous Inflationary Fixed-Point Systems (`MultiIFP`) -/

/-- A simultaneous inflationary first-order fixed-point system over language `L` with free
parameter variables `α`. Starting from `R^0 = ⊥`, each step updates
`R^{n+1}_i = R^n_i ∪ {z | stepForm i holds in (M, R^n) at (v, z)}`, and the output predicate
evaluates `postForm` in `(M, R^∞)` at `v`. -/
structure MultiIFP (L : Language.{u, v}) (α : Type) : Type (max u v) where
  /-- Number of simultaneously iterated relations. -/
  numRel : ℕ
  /-- Arity of each iterated relation. -/
  arity : Fin numRel → ℕ
  /-- First-order step formula for relation `i` with parameters `α` and tuple `Fin (arity i)`. -/
  stepForm : ∀ i : Fin numRel, (addRels L arity).Formula (α ⊕ Fin (arity i))
  /-- First-order post-formula evaluated on the limit interpretation `R^∞`. -/
  postForm : (addRels L arity).Formula α

namespace MultiIFP

variable {L : Language.{u, v}} {α : Type}

/-- One simultaneous inflationary step `R ↦ R ∪ stepForm(R)`. -/
@[expose] def step (S : MultiIFP L α) (M : Type w) [inst : L.Structure M] (v : α → M)
    (R : RelInterp S.arity M) : RelInterp S.arity M :=
  fun i => R i ∪ {z | @Formula.Realize _ M (@addRelsStruct L _ S.arity M inst R) _
    (S.stepForm i) (Sum.elim v z)}

theorem le_step (S : MultiIFP L α) (M : Type w) [inst : L.Structure M] (v : α → M)
    (R : RelInterp S.arity M) : R ≤ S.step M v R := by
  intro i
  change R i ⊆ R i ∪ {z | @Formula.Realize _ M (@addRelsStruct L _ S.arity M inst R) _
    (S.stepForm i) (Sum.elim v z)}
  exact Set.subset_union_left

/-- Stage `n` of the inflationary iteration starting from `⊥`. -/
@[expose] def stage (S : MultiIFP L α) (M : Type w) [L.Structure M] (v : α → M) :
    ℕ → RelInterp S.arity M
  | 0 => ⊥
  | n + 1 => S.step M v (S.stage M v n)

theorem stage_monotone (S : MultiIFP L α) (M : Type w) [L.Structure M] (v : α → M) :
    Monotone (S.stage M v) :=
  monotone_nat_of_le_succ fun n => S.le_step M v (S.stage M v n)

theorem stage_eq_of_step_eq (S : MultiIFP L α) (M : Type w) [L.Structure M] (v : α → M)
    {n : ℕ} (hfix : S.step M v (S.stage M v n) = S.stage M v n) :
    ∀ k, S.stage M v (n + k) = S.stage M v n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.step M v (S.stage M v (n + k)) = S.stage M v n
    rw [ih, hfix]

/-- Limit interpretation `R^∞ = ⋃ n, stage n`. -/
@[expose] def fixpoint (S : MultiIFP L α) (M : Type w) [L.Structure M] (v : α → M) :
    RelInterp S.arity M :=
  fun i => ⋃ n, S.stage M v n i

theorem stage_le_fixpoint (S : MultiIFP L α) (M : Type w) [L.Structure M] (v : α → M) (n : ℕ) :
    S.stage M v n ≤ S.fixpoint M v :=
  fun _ _ hx => Set.mem_iUnion.mpr ⟨n, hx⟩

theorem fixpoint_eq_stage_of_step_eq (S : MultiIFP L α) (M : Type w) [L.Structure M] (v : α → M)
    {n : ℕ} (hfix : S.step M v (S.stage M v n) = S.stage M v n) :
    S.fixpoint M v = S.stage M v n := by
  funext i; ext z
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
    by_cases hmn : m ≤ n
    · exact S.stage_monotone M v hmn i hm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmn)
      rwa [S.stage_eq_of_step_eq M v hfix k] at hm
  · exact fun hz => Set.mem_iUnion.mpr ⟨n, hz⟩

/-- Stabilization bound on a finite domain `M`: total number of tuples across all relations. -/
noncomputable def finiteBound (S : MultiIFP L α) (M : Type w) [Finite M] : ℕ :=
  let _ := Fintype.ofFinite M
  Fintype.card (Σ i : Fin S.numRel, Fin (S.arity i) → M)

/-- On any finite structure `M`, the inflationary iteration stabilizes within `finiteBound`
steps. -/
theorem step_stage_finiteBound (S : MultiIFP L α) (M : Type w) [L.Structure M] [Finite M]
    (v : α → M) :
    S.step M v (S.stage M v (S.finiteBound M)) = S.stage M v (S.finiteBound M) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let toFS (R : RelInterp S.arity M) : Finset (Σ i : Fin S.numRel, Fin (S.arity i) → M) :=
    Finset.univ.filter fun p => p.2 ∈ R p.1
  have hle_bound : ∀ R : RelInterp S.arity M, (toFS R).card ≤ S.finiteBound M := fun R => by
    simpa only [finiteBound] using Finset.card_le_univ (toFS R)
  have hlt_of_ne : ∀ {R₁ R₂ : RelInterp S.arity M}, R₁ ≤ R₂ → R₁ ≠ R₂ →
      (toFS R₁).card < (toFS R₂).card := by
    intro R₁ R₂ hle hne
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro p hp
      simp only [toFS, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hle p.1 hp
    · intro heq
      apply hne; funext i; ext z
      have := Finset.ext_iff.mp heq ⟨i, z⟩
      simpa only [toFS, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hgrowth : ∀ n : ℕ,
      S.step M v (S.stage M v n) = S.stage M v n ∨ n ≤ (toFS (S.stage M v n)).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
        rcases ih with hfix | hcard
        · left
          change S.step M v (S.step M v (S.stage M v n)) = S.step M v (S.stage M v n)
          rw [hfix, hfix]
        · by_cases heq : S.stage M v (n + 1) = S.stage M v n
          · left
            rw [heq]; exact heq
          · right
            have hlt := hlt_of_ne (S.stage_monotone M v (Nat.le_add_right n 1)) (Ne.symm heq)
            omega
  rcases hgrowth (S.finiteBound M) with hfix | hcard
  · exact hfix
  · by_contra hne
    have hlt :=
      hlt_of_ne (S.stage_monotone M v (Nat.le_add_right (S.finiteBound M) 1)) (Ne.symm hne)
    have hle := hle_bound (S.stage M v (S.finiteBound M + 1))
    omega

theorem stage_eq_fixpoint_of_finite (S : MultiIFP L α) (M : Type w) [L.Structure M] [Finite M]
    (v : α → M) : S.stage M v (S.finiteBound M) = S.fixpoint M v :=
  (S.fixpoint_eq_stage_of_step_eq M v (S.step_stage_finiteBound M v)).symm

/-- Semantics of a `MultiIFP` system on an `L`-structure `M`. -/
@[expose] def Realize (S : MultiIFP L α) {M : Type w} [inst : L.Structure M] (v : α → M) : Prop :=
  @Formula.Realize _ M (@addRelsStruct L _ S.arity M inst (S.fixpoint M v)) _ S.postForm v

theorem realize_def (S : MultiIFP L α) {M : Type w} [inst : L.Structure M] (v : α → M) :
    S.Realize v ↔
      @Formula.Realize _ M (@addRelsStruct L _ S.arity M inst (S.fixpoint M v)) _
        S.postForm v := by rfl

/-- Map a `MultiIFP` along a language homomorphism `f : L₁ →ᴸ L₂`. -/
abbrev mapLang {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) (S : MultiIFP L₁ α) :
    MultiIFP L₂ α where
  numRel := S.numRel
  arity := S.arity
  stepForm i := (liftAddRels f S.arity).onFormula (S.stepForm i)
  postForm := (liftAddRels f S.arity).onFormula S.postForm

theorem realize_mapLang {L₁ L₂ : Language.{u, v}} (f : L₁ →ᴸ L₂) (S : MultiIFP L₁ α)
    {M : Type w} [inst₁ : L₁.Structure M] [inst₂ : Language.Structure L₂ M]
    [hExp : @LHom.IsExpansionOn _ _ f M inst₁ inst₂] (v : α → M) :
    (S.mapLang f).Realize v ↔ S.Realize v := by
  have hstep : ∀ R : RelInterp S.arity M,
      (S.mapLang f).step M v R = S.step M v R := fun R => by
    funext i; ext z
    let _ := @addRelsStruct L₁ _ S.arity M inst₁ R
    let _ := @addRelsStruct L₂ _ S.arity M inst₂ R
    let _ := @liftAddRels_isExpansionOn L₁ L₂ f S.numRel S.arity M inst₁ inst₂ hExp R
    refine or_congr Iff.rfl ?_
    exact LHom.realize_onFormula (liftAddRels f S.arity) (S.stepForm i)
  have hstage : ∀ n, (S.mapLang f).stage M v n = S.stage M v n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
        change (S.mapLang f).step M v ((S.mapLang f).stage M v n) = S.step M v (S.stage M v n)
        rw [ih, hstep]
  have hfix : (S.mapLang f).fixpoint M v = S.fixpoint M v := by
    funext i; simp only [fixpoint, hstage]
  change @Formula.Realize _ M
      (@addRelsStruct L₂ _ S.arity M inst₂ ((S.mapLang f).fixpoint M v)) _
      ((liftAddRels f S.arity).onFormula S.postForm) v ↔ _
  rw [hfix]
  let _ := @addRelsStruct L₁ _ S.arity M inst₁ (S.fixpoint M v)
  let _ := @addRelsStruct L₂ _ S.arity M inst₂ (S.fixpoint M v)
  let _ := @liftAddRels_isExpansionOn L₁ L₂ f S.numRel S.arity M inst₁ inst₂ hExp (S.fixpoint M v)
  exact LHom.realize_onFormula (liftAddRels f S.arity) S.postForm

end MultiIFP

/-! ### Part 4: Basic `MultiIFP` Combinators (`ofFO`, `neg`, `conj`, `ex`) -/

section MultiIFPBasic

/-- Zero-relation `MultiIFP` wrapping a plain first-order formula. -/
abbrev multiIFPOfFO {L : Language.{u, v}} {α : Type} (φ : L.Formula α) : MultiIFP L α where
  numRel := 0
  arity := Fin.elim0
  stepForm i := i.elim0
  postForm := (addRelsInl L Fin.elim0).onFormula φ

theorem realize_multiIFP_ofFO {L : Language.{u, v}} {α : Type} (φ : L.Formula α)
    {M : Type w} [inst : L.Structure M] (v : α → M) :
    (multiIFPOfFO φ).Realize v ↔ φ.Realize v := by
  let _ := @addRelsStruct L _ Fin.elim0 M inst ((multiIFPOfFO φ).fixpoint M v)
  let _ := addRelsInl_isExpansionOn (L := L) (ar := Fin.elim0) M ((multiIFPOfFO φ).fixpoint M v)
  exact LHom.realize_onFormula (addRelsInl L Fin.elim0) φ

/-- Negate a `MultiIFP` by negating its post-formula. -/
abbrev multiIFPNeg {L : Language.{u, v}} {α : Type} (S : MultiIFP L α) : MultiIFP L α where
  numRel := S.numRel
  arity := S.arity
  stepForm := S.stepForm
  postForm := ∼S.postForm

theorem realize_multiIFP_neg {L : Language.{u, v}} {α : Type} (S : MultiIFP L α)
    {M : Type w} [inst : L.Structure M] (v : α → M) :
    (multiIFPNeg S).Realize v ↔ ¬ S.Realize v := by
  have hstage : ∀ n, (multiIFPNeg S).stage M v n = S.stage M v n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
        change (multiIFPNeg S).step M v ((multiIFPNeg S).stage M v n) = S.step M v (S.stage M v n)
        rw [ih]; rfl
  have hfix : (multiIFPNeg S).fixpoint M v = S.fixpoint M v := by
    funext i; simp only [MultiIFP.fixpoint, hstage]
  change @Formula.Realize _ M
      (@addRelsStruct L _ S.arity M inst ((multiIFPNeg S).fixpoint M v)) _ (∼S.postForm) v ↔ _
  rw [hfix]
  exact @Formula.realize_not _ M (@addRelsStruct L _ S.arity M inst (S.fixpoint M v)) _ S.postForm v

/-- Conjunction of two `MultiIFP` systems by taking the disjoint union of their relations. -/
abbrev multiIFPConj {L : Language.{u, v}} {α : Type}
    (S₁ S₂ : MultiIFP L α) : MultiIFP L α :=
  let ar : Fin (S₁.numRel + S₂.numRel) → ℕ := Fin.append S₁.arity S₂.arity
  let emb₁ : addRels L S₁.arity →ᴸ addRels L ar :=
    { onFunction := fun _ f => f
      onRelation := fun _ r => match r with
        | .inl r₀ => .inl r₀
        | .inr ⟨⟨i, hi⟩⟩ => .inr ⟨⟨Fin.castAdd S₂.numRel i, by simpa [ar] using hi⟩⟩ }
  let emb₂ : addRels L S₂.arity →ᴸ addRels L ar :=
    { onFunction := fun _ f => f
      onRelation := fun _ r => match r with
        | .inl r₀ => .inl r₀
        | .inr ⟨⟨j, hj⟩⟩ => .inr ⟨⟨Fin.natAdd S₁.numRel j, by simpa [ar] using hj⟩⟩ }
  { numRel := S₁.numRel + S₂.numRel
    arity := ar
    stepForm := Fin.addCases (motive := fun idx => (addRels L ar).Formula (α ⊕ Fin (ar idx)))
      (fun i => (emb₁.onFormula (S₁.stepForm i)).relabel
        (Sum.map id (Fin.cast (Fin.append_left S₁.arity S₂.arity i).symm)))
      (fun j => (emb₂.onFormula (S₂.stepForm j)).relabel
        (Sum.map id (Fin.cast (Fin.append_right S₁.arity S₂.arity j).symm)))
    postForm := emb₁.onFormula S₁.postForm ⊓ emb₂.onFormula S₂.postForm }

theorem realize_multiIFP_conj {L : Language.{u, v}} {α : Type}
    (S₁ S₂ : MultiIFP L α) {M : Type w} [inst : L.Structure M] (v : α → M) :
    (multiIFPConj S₁ S₂).Realize v ↔ S₁.Realize v ∧ S₂.Realize v := by
  let S := multiIFPConj S₁ S₂
  let ar : Fin (S₁.numRel + S₂.numRel) → ℕ := Fin.append S₁.arity S₂.arity
  let emb₁ : addRels L S₁.arity →ᴸ addRels L ar :=
    { onFunction := fun _ f => f
      onRelation := fun _ r => match r with
        | .inl r₀ => .inl r₀
        | .inr ⟨⟨i, hi⟩⟩ => .inr ⟨⟨Fin.castAdd S₂.numRel i, by simpa [ar] using hi⟩⟩ }
  let emb₂ : addRels L S₂.arity →ᴸ addRels L ar :=
    { onFunction := fun _ f => f
      onRelation := fun _ r => match r with
        | .inl r₀ => .inl r₀
        | .inr ⟨⟨j, hj⟩⟩ => .inr ⟨⟨Fin.natAdd S₁.numRel j, by simpa [ar] using hj⟩⟩ }
  let proj₁ (R : RelInterp ar M) : RelInterp S₁.arity M :=
    fun i => {z | (z ∘ Fin.cast (Fin.append_left S₁.arity S₂.arity i)) ∈
      R (Fin.castAdd S₂.numRel i)}
  let proj₂ (R : RelInterp ar M) : RelInterp S₂.arity M :=
    fun j => {z | (z ∘ Fin.cast (Fin.append_right S₁.arity S₂.arity j)) ∈
      R (Fin.natAdd S₁.numRel j)}
  have hExp₁ : ∀ R : RelInterp ar M,
      @LHom.IsExpansionOn _ _ emb₁ M (@addRelsStruct L _ S₁.arity M inst (proj₁ R))
        (@addRelsStruct L _ ar M inst R) := fun R => by
    refine @LHom.IsExpansionOn.mk _ _ emb₁ M (@addRelsStruct L _ S₁.arity M inst (proj₁ R))
      (@addRelsStruct L _ ar M inst R) (fun _ _ => rfl) (fun r xs => ?_)
    cases r with
    | inl _ => rfl
    | inr u =>
        rcases u with ⟨⟨i, hi⟩⟩; subst hi
        change ((xs ∘ Fin.cast _) ∈ R (Fin.castAdd S₂.numRel i)) =
          (((xs ∘ Fin.cast rfl) ∘ Fin.cast _) ∈ R (Fin.castAdd S₂.numRel i))
        exact congrArg (· ∈ R (Fin.castAdd S₂.numRel i))
          (funext fun p => congrArg xs (Fin.ext rfl))
  have hExp₂ : ∀ R : RelInterp ar M,
      @LHom.IsExpansionOn _ _ emb₂ M (@addRelsStruct L _ S₂.arity M inst (proj₂ R))
        (@addRelsStruct L _ ar M inst R) := fun R => by
    refine @LHom.IsExpansionOn.mk _ _ emb₂ M (@addRelsStruct L _ S₂.arity M inst (proj₂ R))
      (@addRelsStruct L _ ar M inst R) (fun _ _ => rfl) (fun r xs => ?_)
    cases r with
    | inl _ => rfl
    | inr u =>
        rcases u with ⟨⟨j, hj⟩⟩; subst hj
        change ((xs ∘ Fin.cast _) ∈ R (Fin.natAdd S₁.numRel j)) =
          (((xs ∘ Fin.cast rfl) ∘ Fin.cast _) ∈ R (Fin.natAdd S₁.numRel j))
        exact congrArg (· ∈ R (Fin.natAdd S₁.numRel j))
          (funext fun p => congrArg xs (Fin.ext rfl))
  have hstage : ∀ n, proj₁ (S.stage M v n) = S₁.stage M v n ∧
      proj₂ (S.stage M v n) = S₂.stage M v n := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · funext i; ext z; exact Iff.rfl
        · funext j; ext z; exact Iff.rfl
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · funext i; ext z
          change (z ∘ Fin.cast (Fin.append_left S₁.arity S₂.arity i)) ∈
            S.step M v (S.stage M v n) (Fin.castAdd S₂.numRel i) ↔ _
          refine or_congr (by rw [← ih.1]; rfl) ?_
          have hExp₁' : @LHom.IsExpansionOn _ _ emb₁ M
              (@addRelsStruct L _ S₁.arity M inst (S₁.stage M v n))
              (@addRelsStruct L _ ar M inst (S.stage M v n)) := by
            rw [← ih.1]; exact hExp₁ (S.stage M v n)
          let _ := @addRelsStruct L _ ar M inst (S.stage M v n)
          let _ := @addRelsStruct L _ S₁.arity M inst (S₁.stage M v n)
          let _ := hExp₁'
          change (S.stepForm (Fin.castAdd S₂.numRel i)).Realize
              (Sum.elim v (z ∘ Fin.cast (Fin.append_left S₁.arity S₂.arity i))) ↔ _
          simp only [S, multiIFPConj, Fin.addCases_left, Formula.realize_relabel]
          rw [LHom.realize_onFormula emb₁ (S₁.stepForm i)]
          have harg : Sum.elim v (z ∘ Fin.cast (Fin.append_left S₁.arity S₂.arity i)) ∘
              Sum.map id (Fin.cast (Fin.append_left S₁.arity S₂.arity i).symm) = Sum.elim v z := by
            funext x; cases x with
            | inl _ => rfl
            | inr p => simp
          rw [harg]; rfl
        · funext j; ext z
          change (z ∘ Fin.cast (Fin.append_right S₁.arity S₂.arity j)) ∈
            S.step M v (S.stage M v n) (Fin.natAdd S₁.numRel j) ↔ _
          refine or_congr (by rw [← ih.2]; rfl) ?_
          have hExp₂' : @LHom.IsExpansionOn _ _ emb₂ M
              (@addRelsStruct L _ S₂.arity M inst (S₂.stage M v n))
              (@addRelsStruct L _ ar M inst (S.stage M v n)) := by
            rw [← ih.2]; exact hExp₂ (S.stage M v n)
          let _ := @addRelsStruct L _ ar M inst (S.stage M v n)
          let _ := @addRelsStruct L _ S₂.arity M inst (S₂.stage M v n)
          let _ := hExp₂'
          change (S.stepForm (Fin.natAdd S₁.numRel j)).Realize
              (Sum.elim v (z ∘ Fin.cast (Fin.append_right S₁.arity S₂.arity j))) ↔ _
          simp only [S, multiIFPConj, Fin.addCases_right, Formula.realize_relabel]
          rw [LHom.realize_onFormula emb₂ (S₂.stepForm j)]
          have harg : Sum.elim v (z ∘ Fin.cast (Fin.append_right S₁.arity S₂.arity j)) ∘
              Sum.map id (Fin.cast (Fin.append_right S₁.arity S₂.arity j).symm) = Sum.elim v z := by
            funext x; cases x with
            | inl _ => rfl
            | inr p => simp
          rw [harg]; rfl
  have hfix₁ : proj₁ (S.fixpoint M v) = S₁.fixpoint M v := by
    funext i; ext z
    simp only [proj₁, MultiIFP.fixpoint, Set.mem_ofPred_eq]
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun n => by
      change z ∈ proj₁ (S.stage M v n) i ↔ z ∈ S₁.stage M v n i
      rw [(hstage n).1]
  have hfix₂ : proj₂ (S.fixpoint M v) = S₂.fixpoint M v := by
    funext j; ext z
    simp only [proj₂, MultiIFP.fixpoint, Set.mem_ofPred_eq]
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun n => by
      change z ∈ proj₂ (S.stage M v n) j ↔ z ∈ S₂.stage M v n j
      rw [(hstage n).2]
  have hExp₁f : @LHom.IsExpansionOn _ _ emb₁ M
      (@addRelsStruct L _ S₁.arity M inst (S₁.fixpoint M v))
      (@addRelsStruct L _ ar M inst (S.fixpoint M v)) := by
    rw [← hfix₁]; exact hExp₁ (S.fixpoint M v)
  have hExp₂f : @LHom.IsExpansionOn _ _ emb₂ M
      (@addRelsStruct L _ S₂.arity M inst (S₂.fixpoint M v))
      (@addRelsStruct L _ ar M inst (S.fixpoint M v)) := by
    rw [← hfix₂]; exact hExp₂ (S.fixpoint M v)
  let _ := @addRelsStruct L _ ar M inst (S.fixpoint M v)
  let _ := @addRelsStruct L _ S₁.arity M inst (S₁.fixpoint M v)
  let _ := @addRelsStruct L _ S₂.arity M inst (S₂.fixpoint M v)
  let _ := hExp₁f
  let _ := hExp₂f
  change (emb₁.onFormula S₁.postForm ⊓ emb₂.onFormula S₂.postForm).Realize v ↔ _
  simp only [Formula.realize_inf]
  rw [LHom.realize_onFormula emb₁ S₁.postForm, LHom.realize_onFormula emb₂ S₂.postForm]
  rfl

/-- Existential quantification of a `MultiIFP` over `Option α`: carry the quantified witness `y`
as an extra last coordinate of every iterated relation. -/
abbrev multiIFPEx {L : Language.{u, v}} {α : Type}
    (S : MultiIFP L (Option α)) : MultiIFP L α :=
  let ar' : Fin S.numRel → ℕ := fun i => S.arity i + 1
  let castF : ∀ n, (addRels L S.arity).Functions n → (addRels L ar').Functions n := fun _ f => f
  let relDef : ∀ {l}, (addRels L S.arity).Relations l →
      (addRels L ar').Formula (Unit ⊕ Fin l) := fun r =>
    match r with
    | .inl r₀ => Relations.formula (L := addRels L ar') (.inl r₀) (fun p => .var (.inr p))
    | .inr ⟨⟨i, hi⟩⟩ =>
        let r' : (addRels L ar').Relations (S.arity i + 1) := .inr ⟨⟨i, rfl⟩⟩
        Relations.formula (L := addRels L ar') r'
          (Fin.snoc (fun p : Fin (S.arity i) => .var (.inr (Fin.cast hi p))) (.var (.inl ())))
  let stepRelabel (i : Fin S.numRel) :
      Unit ⊕ (Option α ⊕ Fin (S.arity i)) → α ⊕ Fin (S.arity i + 1)
    | .inl () => .inr (Fin.last (S.arity i))
    | .inr (.inl none) => .inr (Fin.last (S.arity i))
    | .inr (.inl (some a)) => .inl a
    | .inr (.inr j) => .inr j.castSucc
  let postRelabel : Unit ⊕ Option α → α ⊕ Fin 1
    | .inl () => .inr 0
    | .inr none => .inr 0
    | .inr (some a) => .inl a
  { numRel := S.numRel
    arity := ar'
    stepForm := fun i =>
      Formula.relabel (stepRelabel i) (substRels castF relDef (S.stepForm i))
    postForm := foExFin 1
      (Formula.relabel postRelabel (substRels castF relDef S.postForm)) }

theorem realize_multiIFP_ex {L : Language.{u, v}} {α : Type}
    (S : MultiIFP L (Option α)) {M : Type w} [inst : L.Structure M] (v : α → M) :
    (multiIFPEx S).Realize v ↔ ∃ y : M, S.Realize (Option.elim · y v) := by
  let S' := multiIFPEx S
  let ar' : Fin S.numRel → ℕ := fun i => S.arity i + 1
  let castF : ∀ n, (addRels L S.arity).Functions n → (addRels L ar').Functions n := fun _ f => f
  let relDef : ∀ {l}, (addRels L S.arity).Relations l →
      (addRels L ar').Formula (Unit ⊕ Fin l) := fun r =>
    match r with
    | .inl r₀ => Relations.formula (L := addRels L ar') (.inl r₀) (fun p => .var (.inr p))
    | .inr ⟨⟨i, hi⟩⟩ =>
        let r' : (addRels L ar').Relations (S.arity i + 1) := .inr ⟨⟨i, rfl⟩⟩
        Relations.formula (L := addRels L ar') r'
          (Fin.snoc (fun p : Fin (S.arity i) => .var (.inr (Fin.cast hi p))) (.var (.inl ())))
  let slice (R : RelInterp ar' M) (y : M) : RelInterp S.arity M :=
    fun i => {z | Fin.snoc z y ∈ R i}
  have hrelDef : ∀ (R : RelInterp ar' M) (y : M) {l}
      (r : (addRels L S.arity).Relations l) (xs : Fin l → M),
      @Formula.Realize (addRels L ar') M (@addRelsStruct L _ ar' M inst R) _
        (relDef r) (Sum.elim (fun _ => y) xs) ↔
      @Structure.RelMap (addRels L S.arity) M
        (@addRelsStruct L _ S.arity M inst (slice R y)) l r xs := by
    intro R y l r xs
    let _ := @addRelsStruct L _ ar' M inst R
    cases r with
    | inl r₀ =>
        simp only [relDef, Relations.formula, Relations.boundedFormula, Formula.Realize,
          BoundedFormula.Realize, Term.realize_relabel, Term.realize_var]
        rfl
    | inr u =>
        rcases u with ⟨⟨i, hi⟩⟩; subst hi
        simp only [relDef, Relations.formula, Relations.boundedFormula, Formula.Realize,
          BoundedFormula.Realize, Term.realize_relabel]
        let tsnoc : Fin (S.arity i + 1) → (addRels L ar').Term (Unit ⊕ Fin (S.arity i)) :=
          Fin.snoc (fun p : Fin (S.arity i) => Term.var (Sum.inr (Fin.cast rfl p)))
            (Term.var (Sum.inl ()))
        change (fun p => @Term.realize (addRels L ar') M (@addRelsStruct L _ ar' M inst R) _
            (Sum.elim (Sum.elim (fun _ => y) xs) (default : Fin 0 → M) ∘ Sum.inl) (tsnoc p)) ∈
            R i ↔ Fin.snoc xs y ∈ R i
        have heq : (fun p => @Term.realize (addRels L ar') M (@addRelsStruct L _ ar' M inst R) _
            (Sum.elim (Sum.elim (fun _ => y) xs) (default : Fin 0 → M) ∘ Sum.inl) (tsnoc p)) =
            Fin.snoc xs y := by
          funext p
          refine Fin.lastCases ?_ (fun q => ?_) p
          · simp [tsnoc, Fin.snoc_last]
          · simp [tsnoc, Fin.snoc_castSucc]
        rw [heq]
  have hstage : ∀ n (y : M), slice (S'.stage M v n) y = S.stage M (Option.elim · y v) n := by
    intro n
    induction n with
    | zero => intro y; funext i; ext z; exact Iff.rfl
    | succ n ih =>
        intro y; funext i; ext z
        change Fin.snoc z y ∈ S'.step M v (S'.stage M v n) i ↔ _
        refine or_congr (by change z ∈ slice (S'.stage M v n) y i ↔ _; rw [ih y]) ?_
        let _ := @addRelsStruct L _ ar' M inst (S'.stage M v n)
        change (Formula.relabel _ (substRels castF relDef (S.stepForm i))).Realize
            (Sum.elim v (Fin.snoc z y)) ↔ _
        rw [Formula.realize_relabel]
        have hcomp : Sum.elim v (Fin.snoc z y) ∘
            (fun x : Unit ⊕ (Option α ⊕ Fin (S.arity i)) => match x with
              | .inl () => Sum.inr (Fin.last (S.arity i))
              | .inr (.inl none) => Sum.inr (Fin.last (S.arity i))
              | .inr (.inl (some a)) => Sum.inl a
              | .inr (.inr j) => Sum.inr j.castSucc) =
            Sum.elim (fun _ => y) (Sum.elim (Option.elim · y v) z) := by
          funext x
          rcases x with ⟨⟩ | (a | j)
          · simp [Fin.snoc_last]
          · cases a with
            | none => simp [Fin.snoc_last]
            | some a => rfl
          · simp [Fin.snoc_castSucc]
        rw [hcomp]
        have hsub := @realize_substRels (addRels L S.arity) (addRels L ar') _ _ M
          (@addRelsStruct L _ S.arity M inst (slice (S'.stage M v n) y))
          (@addRelsStruct L _ ar' M inst (S'.stage M v n))
          castF (fun _ _ => rfl) relDef (fun _ => y)
          (hrelDef (S'.stage M v n) y) (Sum.elim (Option.elim · y v) z) 0 (S.stepForm i) default
        rw [ih y] at hsub
        exact hsub
  have hfix : ∀ y : M, slice (S'.fixpoint M v) y = S.fixpoint M (Option.elim · y v) := fun y => by
    funext i; ext z
    simp only [slice, MultiIFP.fixpoint, Set.mem_ofPred_eq]
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun n => by
      change z ∈ slice (S'.stage M v n) y i ↔ z ∈ S.stage M (Option.elim · y v) n i
      rw [hstage n y]
  let _ := @addRelsStruct L _ ar' M inst (S'.fixpoint M v)
  change (foExFin 1 (Formula.relabel _ (substRels castF relDef S.postForm))).Realize v ↔ _
  rw [realize_foExFin]
  constructor
  · rintro ⟨ys, hys⟩
    refine ⟨ys 0, ?_⟩
    rw [Formula.realize_relabel] at hys
    have hcomp : Sum.elim v ys ∘
        (fun x : Unit ⊕ Option α => match x with
          | .inl () => Sum.inr (0 : Fin 1)
          | .inr none => Sum.inr (0 : Fin 1)
          | .inr (some a) => Sum.inl a) =
        Sum.elim (fun _ => ys 0) (Option.elim · (ys 0) v) := by
      funext x
      rcases x with ⟨⟩ | a
      · rfl
      · cases a <;> rfl
    rw [hcomp] at hys
    have hsub := @realize_substRels (addRels L S.arity) (addRels L ar') _ _ M
      (@addRelsStruct L _ S.arity M inst (slice (S'.fixpoint M v) (ys 0)))
      (@addRelsStruct L _ ar' M inst (S'.fixpoint M v))
      castF (fun _ _ => rfl) relDef (fun _ => ys 0)
      (hrelDef (S'.fixpoint M v) (ys 0)) (Option.elim · (ys 0) v) 0 S.postForm default
    rw [hfix (ys 0)] at hsub
    exact hsub.mp hys
  · rintro ⟨y, hy⟩
    refine ⟨fun _ => y, ?_⟩
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim v (fun _ : Fin 1 => y) ∘
        (fun x : Unit ⊕ Option α => match x with
          | .inl () => Sum.inr (0 : Fin 1)
          | .inr none => Sum.inr (0 : Fin 1)
          | .inr (some a) => Sum.inl a) =
        Sum.elim (fun _ => y) (Option.elim · y v) := by
      funext x
      rcases x with ⟨⟩ | a
      · rfl
      · cases a <;> rfl
    rw [hcomp]
    have hsub := @realize_substRels (addRels L S.arity) (addRels L ar') _ _ M
      (@addRelsStruct L _ S.arity M inst (slice (S'.fixpoint M v) y))
      (@addRelsStruct L _ ar' M inst (S'.fixpoint M v))
      castF (fun _ _ => rfl) relDef (fun _ => y)
      (hrelDef (S'.fixpoint M v) y) (Option.elim · y v) 0 S.postForm default
    rw [hfix y] at hsub
    exact hsub.mpr hy

end MultiIFPBasic

end Papers.arxiv_2209_04837
