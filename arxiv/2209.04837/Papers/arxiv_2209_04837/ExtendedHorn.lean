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

public import Papers.arxiv_2209_04837.ExpressivenessHierarchy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Second-Order Extended Horn Logic `SO-EHORN` and `SO-EHORN^r`

This module introduces the syntax, semantics, and `co-NP`-complete example for Section 5
(*Expressive Power of Extended Horn Logic*) of Feng and Zhao (`arXiv:2209.04837`,
`revisedhorn.tex:1181-1264`):

* **Definition 7 (`def:Second-order-Extended-Horn`)**: Second-order extended Horn formulas
  (`SO-EHORN`), revised extended Horn formulas (`SO-EHORN^r`), and the `Π²₁-EHORN^r` fragment
  (`IsEHORN`, `IsEHORNR`, `IsPi21`).
* **`Pi11Formula`**: Universal second-order logic `Π¹₁`.
* **Example 4 (`revisedhorn.tex:1225-1264`)**: Encoding propositional CNF unsatisfiability as an
  explicit `Π²₁-EHORN^r` sentence `unsatCNF_SOEHORN`, together with finite satisfiable and
  unsatisfiable witnesses.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Definition 7: `SO-EHORN`, `SO-EHORN^r`, and `Π²₁-EHORN^r` -/

/-- A literal `Q(t̄)` (`pos = true`) or `¬ Q(t̄)` (`pos = false`) over a quantified second-order
relation variable `Q`. In `SO-EHORN` and `SO-EHORN^r`, universal relation variables may occur
both positively and negatively in clause bodies. -/
@[ext]
structure RelationLit (L : Language.{u, v}) {V : Type} (arity : V → ℕ) (α : Type) :
    Type (max u v) where
  /-- Polarity: `true` for positive `Q(t̄)`, `false` for negated `¬ Q(t̄)`. -/
  pos : Bool
  /-- The quantified relation variable. -/
  rel : V
  /-- The term arguments. -/
  args : Fin (arity rel) → L.Term α

namespace RelationLit

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {α β : Type}

/-- Semantics of a quantified-relation literal. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (u : RelationLit L arity α)
    (R : RelInterp arity M) (v : α → M) : Prop :=
  if u.pos then (fun j => (u.args j).realize v) ∈ R u.rel
  else (fun j => (u.args j).realize v) ∉ R u.rel

theorem holds_def {M : Type w} [L.Structure M] (u : RelationLit L arity α)
    (R : RelInterp arity M) (v : α → M) :
    u.Holds R v ↔
      if u.pos then (fun j => (u.args j).realize v) ∈ R u.rel
      else (fun j => (u.args j).realize v) ∉ R u.rel :=
  Iff.rfl

/-- Relabel free first-order variables in a `RelationLit`. -/
@[expose]
def relabel (f : α → β) (u : RelationLit L arity α) : RelationLit L arity β where
  pos := u.pos
  rel := u.rel
  args := fun j => (u.args j).relabel f

@[simp]
theorem holds_relabel {M : Type w} [L.Structure M] (f : α → β) (u : RelationLit L arity α)
    (R : RelInterp arity M) (v : β → M) :
    (u.relabel f).Holds R v ↔ u.Holds R (v ∘ f) := by
  cases h : u.pos <;> simp [Holds, relabel, h, Term.realize_relabel] <;> rfl

end RelationLit

/-- An extended Horn clause (`def:Second-order-Extended-Horn`, `revisedhorn.tex:1190-1220`):
`∀ x̄, (⋀ αₛ) ∧ (⋀ β_lit) ∧ (⋀ β_univ) → H`, where:
* `body` holds positive existential-relation atoms (or universally quantified revised atoms),
* `lits` holds base-vocabulary literals `Q(ȳ)` / `¬ Q(ȳ)`,
* `uLits` holds positive or negated literals over universally quantified relation variables,
* `head` is an existential-relation atom `R_k(z̄)` (`some`) or `⊥` (`none`). -/
structure EHORNClause (L : Language.{u, v}) {V : Type} (arity : V → ℕ) (free : ℕ) :
    Type (max u v) where
  /-- Number of universally quantified first-order variables in this clause. -/
  width : ℕ
  /-- Body relation atoms `R_i(x̄)` or revised atoms `∀ ȳ, R_i(ȳ, z̄)`. -/
  body : List (RevisedAtom L arity (Fin free ⊕ Fin width))
  /-- Base-vocabulary literal guards `Q(ȳ)` or `¬ Q(ȳ)`. -/
  lits : List (Literal L (Fin free ⊕ Fin width))
  /-- Universal-relation literals `P(ȳ)` or `¬ P(ȳ)`. -/
  uLits : List (RelationLit L arity (Fin free ⊕ Fin width))
  /-- Head atom `R_k(z̄)` (`some`) or falsity `⊥` (`none`). -/
  head : Option (RelAtom L arity (Fin free ⊕ Fin width))

namespace EHORNClause

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {free : ℕ}

/-- Semantics of an extended Horn clause under assignment `a : Fin free → M` and relations `R`. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (C : EHORNClause L arity free)
    (R : RelInterp arity M) (a : Fin free → M) : Prop :=
  ∀ x : Fin C.width → M,
    (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) →
    (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
    (∀ u ∈ C.uLits, u.Holds R (Sum.elim a x)) →
    C.head.elim False fun h => h.Holds R (Sum.elim a x)

theorem holds_def {M : Type w} [L.Structure M] (C : EHORNClause L arity free)
    (R : RelInterp arity M) (a : Fin free → M) :
    C.Holds R a ↔ ∀ x : Fin C.width → M,
      (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) →
      (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
      (∀ u ∈ C.uLits, u.Holds R (Sum.elim a x)) →
      C.head.elim False fun h => h.Holds R (Sum.elim a x) :=
  Iff.rfl

/-- Extended revised Horn condition (`SO-EHORN^r`): body and head atoms use existential relation
variables (`q _ = .ex`), while `uLits` only uses universal relation variables (`q _ = .all`). -/
@[expose]
def IsEHORNR (q : V → SOQuantifier) (C : EHORNClause L arity free) : Prop :=
  (∀ α ∈ C.body, q α.rel = .ex) ∧
  (∀ u ∈ C.uLits, q u.rel = .all) ∧
  (∀ h, C.head = some h → q h.rel = .ex)

/-- Extended Horn condition (`SO-EHORN`): `SO-EHORN^r` with non-revised atomic bodies
(`bound = 0`). -/
@[expose]
def IsEHORN (q : V → SOQuantifier) (C : EHORNClause L arity free) : Prop :=
  C.IsEHORNR q ∧ ∀ α ∈ C.body, α.IsAtomic

end EHORNClause

/-- A second-order extended Horn formula (`def:Second-order-Extended-Horn`) over `L` with
`free` free first-order variables. -/
structure SOEHORNFormula (L : Language.{u, v}) (free : ℕ) : Type (max u v) where
  /-- Number of quantified second-order relation variables. -/
  numRel : ℕ
  /-- Arity of each quantified relation variable. -/
  arity : Fin numRel → ℕ
  /-- Quantifier (`∀` or `∃`) for each relation variable. -/
  quant : Fin numRel → SOQuantifier
  /-- Conjunction of universally quantified extended Horn clauses. -/
  clauses : List (EHORNClause L arity free)

namespace SOEHORNFormula

variable {L : Language.{u, v}} {free : ℕ}

/-- Semantics of an extended Horn formula in an `L`-structure `M` at tuple `a`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] (Φ : SOEHORNFormula L free) (a : Fin free → M) : Prop :=
  evalPrefix Φ.quant Φ.arity fun R => ∀ C ∈ Φ.clauses, C.Holds R a

theorem realize_def {M : Type w} [L.Structure M] (Φ : SOEHORNFormula L free) (a : Fin free → M) :
    Φ.Realize a ↔ evalPrefix Φ.quant Φ.arity fun R => ∀ C ∈ Φ.clauses, C.Holds R a :=
  Iff.rfl

/-- `SO-EHORN^r` syntactic fragment condition. -/
@[expose]
def IsEHORNR (Φ : SOEHORNFormula L free) : Prop :=
  ∀ C ∈ Φ.clauses, C.IsEHORNR Φ.quant

/-- `SO-EHORN` syntactic fragment condition. -/
@[expose]
def IsEHORN (Φ : SOEHORNFormula L free) : Prop :=
  ∀ C ∈ Φ.clauses, C.IsEHORN Φ.quant

/-- `Π²₁` second-order prefix (`∀ P₁ ⋯ ∀ Pₙ ∃ R₁ ⋯ ∃ Rₘ`): every universal second-order
quantifier precedes every existential second-order quantifier. -/
@[expose]
def IsPi21 (Φ : SOEHORNFormula L free) : Prop :=
  ∀ i j : Fin Φ.numRel, Φ.quant i = .all → Φ.quant j = .ex → i < j

theorem IsEHORN.isEHORNR {Φ : SOEHORNFormula L free} (h : Φ.IsEHORN) : Φ.IsEHORNR :=
  fun C hC => (h C hC).1

/-- Every existential `SO-HORN^r` formula is directly a `Π²₁-EHORN^r` formula. -/
abbrev ofSOHorn (Φ : SOHornFormula L free) : SOEHORNFormula L free where
  numRel := Φ.numRel
  arity := Φ.arity
  quant := Φ.quant
  clauses := Φ.clauses.map fun C =>
    { width := C.width
      body := C.body
      lits := C.lits
      uLits := []
      head := C.head }

theorem ofSOHorn_isEHORNR {Φ : SOHornFormula L free} (hEx : Φ.IsExistential) :
    (ofSOHorn Φ).IsEHORNR := by
  intro C' hC'
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hC'
  exact ⟨fun α _ => hEx α.rel, fun _ hu => (List.not_mem_nil hu).elim, fun h _ => hEx h.rel⟩

theorem ofSOHorn_isPi21 {Φ : SOHornFormula L free} (hEx : Φ.IsExistential) :
    (ofSOHorn Φ).IsPi21 := by
  intro i _ hi _
  change Φ.quant i = .all at hi
  have h1 : Φ.quant i = .ex := hEx i
  rw [hi] at h1
  cases h1

theorem realize_ofSOHorn {M : Type w} [L.Structure M] (Φ : SOHornFormula L free)
    (hR : Φ.IsHornR) (a : Fin free → M) :
    (ofSOHorn Φ).Realize a ↔ Φ.Realize a := by
  refine evalPrefix_congr fun R => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun C hC => ?_
  have hfo : C.foGuards = [] := hR C hC
  rw [EHORNClause.holds_def, HornClause.holds_def]
  refine forall_congr' fun x => ?_
  simp [hfo]

end SOEHORNFormula

/-! ### `Π¹₁` (Universal Second-Order Logic) -/

/-- A `Π¹₁` formula `∀ P₀ ⋯ ∀ P_{n-1}, φ` over `L` with `free` free first-order variables. -/
structure Pi11Formula (L : Language.{u, v}) (free : ℕ) : Type (max u v) where
  /-- Number of universally quantified second-order relation variables. -/
  numRel : ℕ
  /-- Arity of each quantified relation variable. -/
  arity : Fin numRel → ℕ
  /-- First-order matrix over `L` extended by the quantified relation symbols. -/
  matrix : (addRels L arity).Formula (Fin free)

namespace Pi11Formula

/-- Semantics of a `Π¹₁` formula in an `L`-structure `M` at tuple `a`. -/
@[expose]
def Realize {L : Language.{u, v}} {free : ℕ} {M : Type w} [L.Structure M]
    (Φ : Pi11Formula L free) (a : Fin free → M) : Prop :=
  ∀ R : RelInterp Φ.arity M,
    @Formula.Realize (addRels L Φ.arity) M (addRelsStruct M R) _ Φ.matrix a

theorem realize_def {L : Language.{u, v}} {free : ℕ} {M : Type w} [L.Structure M]
    (Φ : Pi11Formula L free) (a : Fin free → M) :
    Φ.Realize a ↔ ∀ R : RelInterp Φ.arity M,
      @Formula.Realize (addRels L Φ.arity) M (addRelsStruct M R) _ Φ.matrix a :=
  Iff.rfl

end Pi11Formula

/-! ### Example 4: Propositional CNF Unsatisfiability in `SO-EHORN^r` -/

section Example4

/-- Vocabulary `⟨A, Cla, Var, P, N⟩` for propositional CNF formulas
(`revisedhorn.tex:1227-1233`): unary relations `Cla`, `Var` and binary relations `P`, `N`. -/
@[expose]
def cnfLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Bool
    | 2 => Bool
    | _ => Empty

/-- `cnfLang` is relational. -/
instance : cnfLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Clause predicate `Cla(x)`. -/
@[expose]
def claRel : cnfLang.Relations 1 := true

/-- Variable predicate `Var(y)`. -/
@[expose]
def varRel : cnfLang.Relations 1 := Bool.false

/-- Positive occurrence predicate `P(x, y)`. -/
@[expose]
def posRel : cnfLang.Relations 2 := Bool.true

/-- Negative occurrence predicate `N(x, y)`. -/
@[expose]
def negRel : cnfLang.Relations 2 := Bool.false

/-- Clause variables `x` (`0`) and `y` (`1`) for `unsatCNF_SOEHORN`. -/
abbrev cnfVar (k : Fin 2) : cnfLang.Term (Fin 0 ⊕ Fin 2) := .var (.inr k)

/-- The `Π²₁-EHORN^r` sentence `Φ` from **Example 4** (`revisedhorn.tex:1252-1257`) expressing
that the propositional CNF formula encoded by `⟨A, Cla, Var, P, N⟩` is unsatisfiable:
`∀ X ∃ Y, (∃ z, ¬ Y(z)) ∧ ∀ x y, (¬ Cla(x) → Y(x)) ∧ (Cla(x) ∧ Var(y) ∧ P(x, y) ∧ X(y) → Y(x))`
`∧ (Cla(x) ∧ Var(y) ∧ N(x, y) ∧ ¬ X(y) → Y(x))`. -/
abbrev unsatCNF_SOEHORN : SOEHORNFormula cnfLang 0 where
  numRel := 2
  arity := fun _ => 1
  quant := ![.all, .ex]
  clauses :=
    [ { width := 0
        body := [⟨1, 1, ![.var (.inr 0)]⟩]
        lits := []
        uLits := []
        head := none },
      { width := 1
        body := []
        lits := [⟨false, .rel claRel ![.var (.inr 0)]⟩]
        uLits := []
        head := some ⟨1, ![.var (.inr 0)]⟩ },
      { width := 2
        body := []
        lits :=
          [ ⟨true, .rel claRel ![cnfVar 0]⟩
          , ⟨true, .rel varRel ![cnfVar 1]⟩
          , ⟨true, .rel posRel ![cnfVar 0, cnfVar 1]⟩ ]
        uLits := [⟨true, 0, ![cnfVar 1]⟩]
        head := some ⟨1, ![cnfVar 0]⟩ },
      { width := 2
        body := []
        lits :=
          [ ⟨true, .rel claRel ![cnfVar 0]⟩
          , ⟨true, .rel varRel ![cnfVar 1]⟩
          , ⟨true, .rel negRel ![cnfVar 0, cnfVar 1]⟩ ]
        uLits := [⟨false, 0, ![cnfVar 1]⟩]
        head := some ⟨1, ![cnfVar 0]⟩ } ]

theorem unsatCNF_SOEHORN_isEHORNR : unsatCNF_SOEHORN.IsEHORNR := by
  intro C hC
  simp only [unsatCNF_SOEHORN, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩
  · intro α hα; simp only [List.mem_singleton] at hα; subst hα; rfl
  · intro _ hu; simp at hu
  · intro _ hh; simp at hh
  · intro _ hα; simp at hα
  · intro _ hu; simp at hu
  · intro h hh; simp only [Option.some.injEq] at hh; subst hh; rfl
  · intro _ hα; simp at hα
  · intro u hu; simp only [List.mem_singleton] at hu; subst hu; rfl
  · intro h hh; simp only [Option.some.injEq] at hh; subst hh; rfl
  · intro _ hα; simp at hα
  · intro u hu; simp only [List.mem_singleton] at hu; subst hu; rfl
  · intro h hh; simp only [Option.some.injEq] at hh; subst hh; rfl

theorem unsatCNF_SOEHORN_isPi21 : unsatCNF_SOEHORN.IsPi21 := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp_all [unsatCNF_SOEHORN]

private lemma fin1_eq_vec {α : Type*} (f : Fin 1 → α) : f = ![f 0] := by
  funext j; fin_cases j; rfl

private lemma fin2_eq_vec {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  funext j; fin_cases j <;> rfl

/-- **Example 4** (`revisedhorn.tex:1262-1264`):
On any `cnfLang`-structure `M`, `unsatCNF_SOEHORN` holds if and only if no Boolean valuation
`X : Set M` satisfies every clause `x` (`Cla(x)`). -/
theorem example4_unsat_soEhornR (M : Type w) [cnfLang.Structure M] :
    unsatCNF_SOEHORN.Realize (M := M) Fin.elim0 ↔
      ¬ ∃ X : Set M, ∀ x : M, RelMap claRel ![x] →
        ∃ y : M, RelMap varRel ![y] ∧
          ((RelMap posRel ![x, y] ∧ y ∈ X) ∨ (RelMap negRel ![x, y] ∧ y ∉ X)) := by
  change (∀ X : Set (Fin 1 → M), ∃ Y : Set (Fin 1 → M),
    ∀ C ∈ unsatCNF_SOEHORN.clauses,
      C.Holds (Fin.cons X (Fin.cons Y fun i => i.elim0)) Fin.elim0) ↔ _
  constructor
  · rintro h ⟨X, hX⟩
    obtain ⟨Y, hY⟩ := h {v | v 0 ∈ X}
    have hc1 := hY _ (List.mem_cons_self ..) Fin.elim0
    by_cases hAll : ∀ u : Fin 1 → M, u ∈ Y
    · apply hc1 (fun α hα u => by
        rw [List.mem_singleton] at hα
        subst hα
        exact hAll _)
        (fun _ hl => nomatch hl) (fun _ hu => nomatch hu)
    · push Not at hAll
      obtain ⟨zvec, hz⟩ := hAll
      let z := zvec 0
      have hz' : ![z] ∉ Y := by
        intro hmem; apply hz
        rwa [fin1_eq_vec zvec]
      have hCla : RelMap claRel ![z] := by
        by_contra hNCla
        have hc2 := hY _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ![z]
          (fun _ h => nomatch h)
          (fun l hl => by
            rw [List.mem_singleton] at hl
            subst hl
            rw [Literal.realize_mk, AtomFormula.realize_rel]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [fin1_eq_vec (fun j => _)]
            exact hNCla)
          (fun _ hu => nomatch hu)
        dsimp only [Option.elim] at hc2
        rw [RelAtom.holds_def] at hc2
        change (fun j : Fin 1 => _) ∈ Y at hc2
        rw [fin1_eq_vec (fun j => _)] at hc2
        exact hz' hc2
      obtain ⟨y, hyVar, ⟨hPos, hyX⟩ | ⟨hNeg, hyNX⟩⟩ := hX z hCla
      · have hc3 := hY _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          ![z, y] (fun _ h => nomatch h)
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · rw [Literal.realize_mk, AtomFormula.realize_rel]
              simp only [↓reduceIte]
              rw [fin1_eq_vec (fun j => _)]
              exact hCla
            · rw [Literal.realize_mk, AtomFormula.realize_rel]
              simp only [↓reduceIte]
              rw [fin1_eq_vec (fun j => _)]
              exact hyVar
            · rw [Literal.realize_mk, AtomFormula.realize_rel]
              simp only [↓reduceIte]
              rw [fin2_eq_vec (fun j => _)]
              exact hPos)
          (fun u hu => by
            rw [List.mem_singleton] at hu
            subst hu
            simpa [RelationLit.holds_def] using hyX)
        dsimp only [Option.elim] at hc3
        rw [RelAtom.holds_def] at hc3
        change (fun j : Fin 1 => _) ∈ Y at hc3
        rw [fin1_eq_vec (fun j => _)] at hc3
        exact hz' hc3
      · have hc4 := hY _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          ![z, y] (fun _ h => nomatch h)
          (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl
            · rw [Literal.realize_mk, AtomFormula.realize_rel]
              simp only [↓reduceIte]
              rw [fin1_eq_vec (fun j => _)]
              exact hCla
            · rw [Literal.realize_mk, AtomFormula.realize_rel]
              simp only [↓reduceIte]
              rw [fin1_eq_vec (fun j => _)]
              exact hyVar
            · rw [Literal.realize_mk, AtomFormula.realize_rel]
              simp only [↓reduceIte]
              rw [fin2_eq_vec (fun j => _)]
              exact hNeg)
          (fun u hu => by
            rw [List.mem_singleton] at hu
            subst hu
            simpa [RelationLit.holds_def] using hyNX)
        dsimp only [Option.elim] at hc4
        rw [RelAtom.holds_def] at hc4
        change (fun j : Fin 1 => _) ∈ Y at hc4
        rw [fin1_eq_vec (fun j => _)] at hc4
        exact hz' hc4
  · intro hUnsat X
    have hX : ¬ ∀ x : M, RelMap claRel ![x] →
        ∃ y : M, RelMap varRel ![y] ∧
          ((RelMap posRel ![x, y] ∧ y ∈ {m | ![m] ∈ X}) ∨
           (RelMap negRel ![x, y] ∧ y ∉ {m | ![m] ∈ X})) :=
      fun hsat => hUnsat ⟨{m | ![m] ∈ X}, hsat⟩
    push Not at hX
    obtain ⟨z, hzCla, hzFal⟩ := hX
    refine ⟨{v | v 0 ≠ z}, fun C hC => ?_⟩
    simp only [unsatCNF_SOEHORN, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · intro x hB _ _
      have hz := hB _ (List.mem_singleton.mpr rfl) ![z]
      dsimp only [Fin.cons, Set.mem_ofPred_eq] at hz
      exact hz rfl
    · intro x _ hl _
      have hNCla : ¬ RelMap claRel ![x 0] := by
        have h1 := hl _ (List.mem_singleton.mpr rfl)
        rw [Literal.realize_mk, AtomFormula.realize_rel] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rwa [fin1_eq_vec (fun j => _)] at h1
      dsimp only [Option.elim]
      rw [RelAtom.holds_def]
      dsimp only [Fin.cons, Set.mem_ofPred_eq]
      intro hEq
      have h0 : x 0 = z := hEq
      exact hNCla (h0 ▸ hzCla)
    · intro x _ hl hu
      have hc2 : RelMap varRel ![x 1] := by
        have h1 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [Literal.realize_mk, AtomFormula.realize_rel] at h1
        simp only [↓reduceIte] at h1
        rwa [fin1_eq_vec (fun j => _)] at h1
      have hc3 : RelMap posRel ![x 0, x 1] := by
        have h1 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        rw [Literal.realize_mk, AtomFormula.realize_rel] at h1
        simp only [↓reduceIte] at h1
        rwa [fin2_eq_vec (fun j => _)] at h1
      have hxX : ![x 1] ∈ X := by
        have h1 := hu _ (List.mem_singleton.mpr rfl)
        rw [RelationLit.holds_def] at h1
        simp only [↓reduceIte] at h1
        change (fun j : Fin 1 => _) ∈ X at h1
        rwa [fin1_eq_vec (fun j => _)] at h1
      dsimp only [Option.elim]
      rw [RelAtom.holds_def]
      dsimp only [Fin.cons, Set.mem_ofPred_eq]
      intro hEq
      have h0 : x 0 = z := hEq
      exact (hzFal (x 1) hc2).1 (h0 ▸ hc3) hxX
    · intro x _ hl hu
      have hc2 : RelMap varRel ![x 1] := by
        have h1 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [Literal.realize_mk, AtomFormula.realize_rel] at h1
        simp only [↓reduceIte] at h1
        rwa [fin1_eq_vec (fun j => _)] at h1
      have hc3 : RelMap negRel ![x 0, x 1] := by
        have h1 := hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        rw [Literal.realize_mk, AtomFormula.realize_rel] at h1
        simp only [↓reduceIte] at h1
        rwa [fin2_eq_vec (fun j => _)] at h1
      have hxX : ![x 1] ∉ X := by
        have h1 := hu _ (List.mem_singleton.mpr rfl)
        rw [RelationLit.holds_def] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        change (fun j : Fin 1 => _) ∉ X at h1
        rwa [fin1_eq_vec (fun j => _)] at h1
      dsimp only [Option.elim]
      rw [RelAtom.holds_def]
      dsimp only [Fin.cons, Set.mem_ofPred_eq]
      intro hEq
      have h0 : x 0 = z := hEq
      exact hxX ((hzFal (x 1) hc2).2 (h0 ▸ hc3))

/-- Concrete satisfiable CNF instance `(p₁ ∨ p₃) ∧ (p₂ ∨ ¬ p₃) ∧ (p₁ ∨ p₂)` from Example 4
(`revisedhorn.tex:1236-1248`), falsifying `unsatCNF_SOEHORN`. -/
@[expose, instance_reducible]
def example4SatStruct : cnfLang.Structure (Fin 3) where
  RelMap {n} r x :=
    match n, r with
    | 1, true => True
    | 1, false => True
    | 2, true =>
      (x 0 = 0 ∧ (x 1 = 0 ∨ x 1 = 2)) ∨
      (x 0 = 1 ∧ x 1 = 1) ∨
      (x 0 = 2 ∧ (x 1 = 0 ∨ x 1 = 1))
    | 2, false => x 0 = 1 ∧ x 1 = 2

theorem example4_sat_witness :
    let _ := example4SatStruct
    ¬ unsatCNF_SOEHORN.Realize (M := Fin 3) Fin.elim0 := by
  intro _
  rw [example4_unsat_soEhornR, not_not]
  refine ⟨{0, 1}, fun x _ => ?_⟩
  fin_cases x
  · exact ⟨0, trivial, .inl ⟨.inl ⟨rfl, .inl rfl⟩, by simp⟩⟩
  · exact ⟨1, trivial, .inl ⟨.inr (.inl ⟨rfl, rfl⟩), by simp⟩⟩
  · exact ⟨0, trivial, .inl ⟨.inr (.inr ⟨rfl, .inl rfl⟩), by simp⟩⟩

/-- Concrete unsatisfiable CNF instance `p₁ ∧ ¬ p₁` on `Fin 2`, witnessing non-vacuity of
`unsatCNF_SOEHORN`. -/
@[expose, instance_reducible]
def example4UnsatStruct : cnfLang.Structure (Fin 2) where
  RelMap {n} r x :=
    match n, r with
    | 1, true => True
    | 1, false => x 0 = 0
    | 2, true => x 0 = 0 ∧ x 1 = 0
    | 2, false => x 0 = 1 ∧ x 1 = 0

theorem example4_unsat_witness :
    let _ := example4UnsatStruct
    unsatCNF_SOEHORN.Realize (M := Fin 2) Fin.elim0 := by
  intro _
  rw [example4_unsat_soEhornR]
  rintro ⟨X, hX⟩
  obtain ⟨y0, _, h0⟩ := hX 0 trivial
  obtain ⟨y1, _, h1⟩ := hX 1 trivial
  rcases h0 with ⟨hP0, hy0X⟩ | ⟨hN0, _⟩
  · have : y0 = 0 := hP0.2
    subst this
    rcases h1 with ⟨hP1, _⟩ | ⟨hN1, hy1NX⟩
    · exact absurd hP1.1 (by simp)
    · have : y1 = 0 := hN1.2
      subst this
      exact hy1NX hy0X
  · exact absurd hN0.1 (by simp)

end Example4

end Papers.arxiv_2209_04837
