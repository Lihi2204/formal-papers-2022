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

public import Papers.arxiv_2209_04837.Syntax
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Basic

/-!
# Quantifier Swapping, Generalized Horn Formulas, and Guard Counterexample

This module formalizes Lemma 1, the generalized Horn clause framework, the counterexample to the
literal guard restriction of Proposition 1, and the intersection lemma for Section 3 of Feng and
Zhao (`arXiv:2209.04837`):

* **Lemma 1 (`lemma:UviFOafterExisSO`)**: swapping `∀ x ∃ R φ(x, x̄)` to
  `∃ R' ∀ x φ[R(ȳ) / R'(x, ȳ)](x, x̄)` on full second-order formulas (`SOFormula`), together with
  its dual `∀ x ∀ R ↔ ∀ R' ∀ x`.
* **Generalized Horn clauses (`GenHornClause`, `GenHornFormula`)**: clauses with arbitrary
  second-order `β`-guards not containing the quantified relation variables.
* **Source note counterexample (`prop1_literal_counterexample`)**: the formula
  `∀ P ∃ R ∀ x ∀ y, (P x → R x y) ∧ (R x y → P y)` has no `lits` and no `soGuards`, characterizes
  `|M| ≤ 1`, and is not equivalent on finite structures to any existential `GenHornFormula`
  without equality/inequality literals.
* **Intersection lemma (`forall_exists_horn_iff_coatom_and_univ`)** and clause-expansion
  machinery used in `UniversalElim` to prove the repaired Proposition 1 and Corollary 1.

## Main results

* `Papers.arxiv_2209_04837.lemma1_forall_existsRel`: Lemma 1 (`lemma:UviFOafterExisSO`).
* `Papers.arxiv_2209_04837.forall_forallRel_iff_forallRel_forall`: dual of Lemma 1.
* `Papers.arxiv_2209_04837.prop1_literal_counterexample`: counterexample to Proposition 1
  without equality/inequality literals.

## References

* S. Feng and X. Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*,
  Studies in Logic 5 (2012), 11–34, `arXiv:2209.04837`, Section 3.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Lemma 1: Swapping `∀ x ∃ R` to `∃ R' ∀ x` -/

namespace SOFormula

variable {L : Language.{u, v}}

/-- Lift a relation variable from `Δ` into the left prefix of `Δ ++ Γ`. -/
@[expose]
def liftInl {Δ Γ : List ℕ} {k : ℕ} :
    Operator.RelVar Δ k → Operator.RelVar (Δ ++ Γ) k
  | .here => .here
  | .there rv => .there (liftInl rv)

/-- Lift a relation variable from `Γ` past `Δ` into `Δ ++ Γ`. -/
@[expose]
def liftInr (Δ : List ℕ) {Γ : List ℕ} {k : ℕ} (rv : Operator.RelVar Γ k) :
    Operator.RelVar (Δ ++ Γ) k :=
  rv.lift Δ

/-- Increment the arity at depth `d` in a second-order relation context `Γ`. -/
@[expose, reducible]
def replaceAt : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, r :: Γ => (r + 1) :: Γ
  | d + 1, m :: Γ => m :: replaceAt d Γ

/-- Target relation variable after incrementing arity at a given depth. -/
inductive SkolemRelTarget (Γ : List ℕ) (k : ℕ)
  | same (rv : Operator.RelVar Γ k)
  | succ (rv : Operator.RelVar Γ (k + 1))

/-- Shift a `SkolemRelTarget` under an additional binder of arity `m`. -/
@[expose]
def shiftSkolemTarget {m : ℕ} {Γ : List ℕ} {k : ℕ} :
    SkolemRelTarget Γ k → SkolemRelTarget (m :: Γ) k
  | .same rv => .same (.there rv)
  | .succ rv => .succ (.there rv)

/-- Map a relation variable in `Γ` to a `SkolemRelTarget` in `replaceAt d Γ`. -/
@[expose]
def mapSkolemRelVar : (d : ℕ) → {Γ : List ℕ} → {k : ℕ} →
    Operator.RelVar Γ k → SkolemRelTarget (replaceAt d Γ) k
  | 0, _, _, .here => .succ .here
  | _ + 1, _, _, .here => .same .here
  | 0, _, _, .there rv => .same (.there rv)
  | d + 1, _, _, .there rv => shiftSkolemTarget (mapSkolemRelVar d rv)

/-- Reconstruct a relation atom after Skolemizing relation variable targets at depth `d`. -/
@[expose]
def skolemizeRelTerm {Γ : List ℕ} {k : ℕ} {α : Type}
    (xTerm : L.Term α) (args : Fin k → L.Term α) :
    SkolemRelTarget Γ k → SOFormula L Γ α
  | .same rv' => .rel rv' args
  | .succ rv' => .rel rv' (Fin.cons xTerm args)

/-- Replace every occurrence of the relation variable at depth `d` in `φ` by a relation variable
of arity `r + 1` with distinguished term `xTerm` prepended to its arguments. -/
@[expose]
def skolemizeDepth (d : ℕ) : {Γ : List ℕ} → {α : Type} →
    L.Term α → SOFormula L Γ α → SOFormula L (replaceAt d Γ) α
  | _, _, _, .ofFO φ => .ofFO φ
  | _, _, xTerm, .rel rv args => skolemizeRelTerm xTerm args (mapSkolemRelVar d rv)
  | _, _, xTerm, .neg φ => .neg (skolemizeDepth d xTerm φ)
  | _, _, xTerm, .conj φ ψ => .conj (skolemizeDepth d xTerm φ) (skolemizeDepth d xTerm ψ)
  | _, _, xTerm, .ex φ => .ex (skolemizeDepth d (xTerm.relabel some) φ)
  | _, _, xTerm, .exRel m φ => .exRel m (skolemizeDepth (d + 1) xTerm φ)

private def envReplaceAt {M : Type w} : (d : ℕ) → {Γ : List ℕ} →
    Operator.RelEnv (replaceAt d Γ) M → M → Operator.RelEnv Γ M
  | 0, _ :: _, ρ, a, _, .here => {xs | Fin.cons a xs ∈ ρ .here}
  | _ + 1, _ :: _, ρ, _, _, .here => ρ .here
  | 0, _ :: _, ρ, _, _, .there rv => ρ (.there rv)
  | d + 1, _ :: _, ρ, a, _, .there rv => envReplaceAt d (fun r' => ρ (.there r')) a rv

private theorem realize_shiftSkolemTarget {M : Type w} [L.Structure M]
    {m : ℕ} {Γ : List ℕ} {k : ℕ} {α : Type} (xTerm : L.Term α)
    (args : Fin k → L.Term α) (t : SkolemRelTarget Γ k)
    (ρ : Operator.RelEnv (m :: Γ) M) (v : α → M) :
    (skolemizeRelTerm xTerm args (shiftSkolemTarget (m := m) t)).Realize ρ v ↔
    (skolemizeRelTerm xTerm args t).Realize (fun {_} r' => ρ (.there r')) v := by
  cases t <;> rfl

private theorem envReplaceAt_succ_there {M : Type w} (d m : ℕ) {Γ : List ℕ}
    (ρ : Operator.RelEnv (replaceAt (d + 1) (m :: Γ)) M) (a : M) {k : ℕ}
    (rv : Operator.RelVar Γ k) :
    envReplaceAt (d + 1) ρ a (.there rv) =
      envReplaceAt d (fun {_} r' => ρ (.there r')) a rv := by
  cases d <;> rfl

private theorem realize_skolemizeRel {M : Type w} [L.Structure M]
    (d : ℕ) {Γ : List ℕ} {k : ℕ} {α : Type} (xTerm : L.Term α)
    (rv : Operator.RelVar Γ k) (args : Fin k → L.Term α)
    (ρ : Operator.RelEnv (replaceAt d Γ) M) (v : α → M) :
    (skolemizeRelTerm xTerm args (mapSkolemRelVar d rv)).Realize ρ v ↔
      (fun i => (args i).realize v) ∈ envReplaceAt d ρ (xTerm.realize v) rv := by
  induction rv generalizing d with
  | here =>
    cases d with
    | zero =>
      simp only [mapSkolemRelVar, skolemizeRelTerm, envReplaceAt, Realize, Set.mem_ofPred_eq]
      refine iff_of_eq (congrArg (· ∈ ρ .here) ?_)
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    | succ d =>
      simp only [mapSkolemRelVar, skolemizeRelTerm, envReplaceAt, Realize]
  | there rv ih =>
    cases d with
    | zero =>
      simp only [mapSkolemRelVar, skolemizeRelTerm, envReplaceAt, Realize]
    | succ d =>
      simp only [mapSkolemRelVar]
      rw [envReplaceAt_succ_there, realize_shiftSkolemTarget]
      exact ih d args _

private theorem realize_skolemizeDepth {M : Type w} [L.Structure M]
    {Γ : List ℕ} {α : Type} (φ : SOFormula L Γ α) :
    ∀ (d : ℕ) (xTerm : L.Term α)
      (ρ : Operator.RelEnv (replaceAt d Γ) M) (v : α → M),
      (skolemizeDepth d xTerm φ).Realize ρ v ↔
        φ.Realize (envReplaceAt d ρ (xTerm.realize v)) v := by
  induction φ with
  | ofFO _ =>
    intro _ _ _ _; rfl
  | rel rv args =>
    intro d xTerm ρ v
    exact realize_skolemizeRel d xTerm rv args ρ v
  | neg φ ih =>
    intro d xTerm ρ v
    exact not_congr (ih d xTerm ρ v)
  | conj φ ψ ihφ ihψ =>
    intro d xTerm ρ v
    exact and_congr (ihφ d xTerm ρ v) (ihψ d xTerm ρ v)
  | ex φ ih =>
    intro d xTerm ρ v
    refine exists_congr fun z => (ih d (xTerm.relabel some) ρ (Option.elim · z v)).trans ?_
    have hx : (xTerm.relabel some).realize (Option.elim · z v) = xTerm.realize v := by
      rw [Term.realize_relabel]; rfl
    rw [hx]
  | exRel m φ ih =>
    intro d xTerm ρ v
    refine exists_congr fun S => (ih (d + 1) xTerm (Operator.RelEnv.cons S ρ) v).trans ?_
    refine iff_of_eq (congrArg (fun ρ' => φ.Realize ρ' v) ?_)
    funext k rv; cases rv <;> rfl

/-- The Skolemized body `φ[R(ȳ) / R'(x, ȳ)]` of Lemma 1 (`lemma:UviFOafterExisSO`), where `x` is
bound at `none : Option α` and `R` is bound at `.here`. -/
@[expose]
def skolemizeBody {Γ : List ℕ} {r : ℕ} {α : Type}
    (φ : SOFormula L (r :: Γ) (Option α)) : SOFormula L ((r + 1) :: Γ) (Option α) :=
  skolemizeDepth 0 (.var none) φ

theorem realize_skolemizeBody {M : Type w} [L.Structure M] {Γ : List ℕ} {r : ℕ} {α : Type}
    (φ : SOFormula L (r :: Γ) (Option α)) (R' : Set (Fin (r + 1) → M))
    (ρ : Operator.RelEnv Γ M) (a : M) (v : α → M) :
    (skolemizeBody φ).Realize (Operator.RelEnv.cons R' ρ) (Option.elim · a v) ↔
      φ.Realize (Operator.RelEnv.cons {xs | Fin.cons a xs ∈ R'} ρ) (Option.elim · a v) := by
  refine (realize_skolemizeDepth φ 0 (.var none) (Operator.RelEnv.cons R' ρ) _).trans ?_
  refine iff_of_eq (congrArg (fun ρ' => φ.Realize ρ' (Option.elim · a v)) ?_)
  funext k rv; cases rv <;> rfl

end SOFormula

/-- **Lemma 1** (`lemma:UviFOafterExisSO`, `revisedhorn.tex:329-368`):
Every second-order formula `∀ x ∃ R φ(x, x̄)` is equivalent on all structures to
`∃ R' ∀ x φ[R(ȳ) / R'(x, ȳ)](x, x̄)`. -/
theorem lemma1_forall_existsRel {L : Language.{u, v}} {Γ : List ℕ} {r : ℕ} {α : Type}
    (φ : SOFormula L (r :: Γ) (Option α)) {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (SOFormula.all (.exRel r φ)).Realize ρ v ↔
      (SOFormula.exRel (r + 1) (.all (SOFormula.skolemizeBody φ))).Realize ρ v := by
  simp only [SOFormula.realize_all, SOFormula.realize_exRel, SOFormula.realize_skolemizeBody]
  constructor
  · intro h
    choose R hR using h
    refine ⟨{xs | (fun j => xs j.succ) ∈ R (xs 0)}, fun a => ?_⟩
    refine (iff_of_eq (congrArg (fun ρ' => φ.Realize ρ' (Option.elim · a v)) ?_)).mpr (hR a)
    funext k rv
    cases rv with
    | here => ext xs; rfl
    | there _ => rfl
  · rintro ⟨R', hR'⟩ a
    exact ⟨{xs | Fin.cons a xs ∈ R'}, hR' a⟩

/-- Dual of Lemma 1: `∀ x ∀ R φ(x, x̄)` is equivalent on all structures to
`∀ R' ∀ x φ[R(ȳ) / R'(x, ȳ)](x, x̄)`. -/
theorem forall_forallRel_iff_forallRel_forall {L : Language.{u, v}} {Γ : List ℕ} {r : ℕ} {α : Type}
    (φ : SOFormula L (r :: Γ) (Option α)) {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (SOFormula.all (.allRel r φ)).Realize ρ v ↔
      (SOFormula.allRel (r + 1) (.all (SOFormula.skolemizeBody φ))).Realize ρ v := by
  simp only [SOFormula.realize_all, SOFormula.realize_allRel, SOFormula.realize_skolemizeBody]
  constructor
  · intro h R' a
    exact h a {xs | Fin.cons a xs ∈ R'}
  · intro h a R
    refine (iff_of_eq (congrArg (fun ρ' => φ.Realize ρ' (Option.elim · a v)) ?_)).mpr
      (h {xs | (fun j => xs j.succ) ∈ R} a)
    funext k rv
    cases rv with
    | here => ext xs; rfl
    | there _ => rfl

/-! ### General Horn formulas for Proposition 1 -/

/-- A generalized revised Horn clause whose `β`-guards are arbitrary second-order formulas
over the base language `L` (containing none of the quantified relation variables `R₁, …, Rₘ`),
plus base-vocabulary literals (matching Proposition 1, `revisedhorn.tex:374-401`). -/
structure GenHornClause (L : Language.{u, v}) {V : Type} (arity : V → ℕ) (free : ℕ) :
    Type (max u v + 1) where
  /-- Number of universally quantified first-order variables. -/
  width : ℕ
  /-- Body revised atoms `R_i(x̄)` or `∀ ȳ, R_i(ȳ, z̄)`. -/
  body : List (RevisedAtom L arity (Fin free ⊕ Fin width))
  /-- Literal guards (including equality/inequality literals introduced during elimination). -/
  lits : List (Literal L (Fin free ⊕ Fin width))
  /-- Arbitrary second-order guards `β` containing none of `R₁, …, Rₘ`. -/
  soGuards : List (SOFormula L [] (Fin free ⊕ Fin width))
  /-- Head atom `R_k(z̄)` (`some`) or falsity `⊥` (`none`). -/
  head : Option (RelAtom L arity (Fin free ⊕ Fin width))

namespace GenHornClause

variable {L : Language.{u, v}} {V : Type} {arity : V → ℕ} {free : ℕ}

/-- Semantics of a generalized Horn clause. -/
@[expose]
def Holds {M : Type w} [L.Structure M] (C : GenHornClause L arity free)
    (R : RelInterp arity M) (a : Fin free → M) : Prop :=
  ∀ x : Fin C.width → M,
    (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) →
    (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
    (∀ β ∈ C.soGuards, β.Realize Operator.RelEnv.empty (Sum.elim a x)) →
    C.head.elim False (fun h => h.Holds R (Sum.elim a x))

theorem holds_def {M : Type w} [L.Structure M] (C : GenHornClause L arity free)
    (R : RelInterp arity M) (a : Fin free → M) :
    C.Holds R a ↔ ∀ x : Fin C.width → M,
      (∀ α ∈ C.body, α.Holds R (Sum.elim a x)) →
      (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
      (∀ β ∈ C.soGuards, β.Realize Operator.RelEnv.empty (Sum.elim a x)) →
      C.head.elim False (fun h => h.Holds R (Sum.elim a x)) :=
  Iff.rfl

/-- All body atoms are ordinary atomic formulas (`bound = 0`). -/
@[expose]
def IsAtomicBody (C : GenHornClause L arity free) : Prop :=
  ∀ α ∈ C.body, α.IsAtomic

end GenHornClause

/-- A generalized second-order revised Horn formula (Proposition 1, `revisedhorn.tex:377`). -/
structure GenHornFormula (L : Language.{u, v}) (free : ℕ) : Type (max u v + 1) where
  /-- Number of quantified second-order relation variables. -/
  numRel : ℕ
  /-- Arity of each relation variable. -/
  arity : Fin numRel → ℕ
  /-- Quantifier (`∃` or `∀`) for each relation variable. -/
  quant : Fin numRel → SOQuantifier
  /-- Conjunction of generalized Horn clauses. -/
  clauses : List (GenHornClause L arity free)

namespace GenHornFormula

variable {L : Language.{u, v}} {free : ℕ}

/-- Semantics of a generalized second-order revised Horn formula. -/
@[expose]
def Realize {M : Type w} [L.Structure M] (Φ : GenHornFormula L free) (a : Fin free → M) : Prop :=
  evalPrefix Φ.quant Φ.arity fun R => ∀ C ∈ Φ.clauses, C.Holds R a

theorem realize_def {M : Type w} [L.Structure M] (Φ : GenHornFormula L free) (a : Fin free → M) :
    Φ.Realize a ↔ evalPrefix Φ.quant Φ.arity fun R => ∀ C ∈ Φ.clauses, C.Holds R a :=
  Iff.rfl

/-- All second-order quantifiers are existential. -/
@[expose]
def IsExistential (Φ : GenHornFormula L free) : Prop :=
  ∀ i, Φ.quant i = .ex

/-- All body atoms across all clauses are atomic (`bound = 0`). -/
@[expose]
def IsAtomicBody (Φ : GenHornFormula L free) : Prop :=
  ∀ C ∈ Φ.clauses, C.IsAtomicBody

end GenHornFormula

/-! ### Source note counterexample for literal Proposition 1 condition (2) -/

/-- The formula `∀ P ∃ R ∀ x ∀ y, (P x → R x y) ∧ (R x y → P y)` over the empty language, which
has empty `lits` and empty `soGuards` (`q_j = 0`). It characterizes `|M| ≤ 1`. -/
private def prop1CounterexampleFormula : GenHornFormula Language.empty 0 where
  numRel := 2
  arity := ![1, 2]
  quant := ![.all, .ex]
  clauses :=
    [ { width := 2
        body := [RevisedAtom.ofAtom ⟨0, ![.var (.inr 0)]⟩]
        lits := []
        soGuards := []
        head := some ⟨1, ![.var (.inr 0), .var (.inr 1)]⟩ }
    , { width := 2
        body := [RevisedAtom.ofAtom ⟨1, ![.var (.inr 0), .var (.inr 1)]⟩]
        lits := []
        soGuards := []
        head := some ⟨0, ![.var (.inr 1)]⟩ } ]

@[instance_reducible]
private def emptyStr (n : ℕ) : Language.empty.Structure (Fin n) :=
  ⟨fun f => f.elim, fun r => r.elim⟩

private theorem prop1Counterexample_fin1 :
    @GenHornFormula.Realize Language.empty 0 (Fin 1) (emptyStr 1)
      prop1CounterexampleFormula Fin.elim0 := by
  let _inst1 : Language.empty.Structure (Fin 1) := emptyStr 1
  rw [GenHornFormula.realize_def]
  change evalPrefix ![SOQuantifier.all, SOQuantifier.ex] ![1, 2]
    (fun R => ∀ C ∈ prop1CounterexampleFormula.clauses, C.Holds R Fin.elim0)
  simp only [evalPrefix_succ, evalPrefix_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  intro P
  refine ⟨{t : Fin 2 → Fin 1 | ![t 0] ∈ P}, ?_⟩
  simp only [prop1CounterexampleFormula]
  intro C hC
  cases hC with
  | head =>
    intro x hbody _ _
    have h0 := hbody _ (List.Mem.head _)
    rw [RevisedAtom.holds_ofAtom] at h0
    change _ ∈ P at h0
    change _ ∈ P
    exact Set.mem_of_eq_of_mem (Subsingleton.elim _ _) h0
  | tail _ hC =>
    cases hC with
    | head =>
      intro x hbody _ _
      have h1 := hbody _ (List.Mem.head _)
      rw [RevisedAtom.holds_ofAtom] at h1
      change _ ∈ P at h1
      change _ ∈ P
      exact Set.mem_of_eq_of_mem (Subsingleton.elim _ _) h1
    | tail _ h => cases h

private theorem prop1Counterexample_not_fin2 :
    ¬ @GenHornFormula.Realize Language.empty 0 (Fin 2) (emptyStr 2)
        prop1CounterexampleFormula Fin.elim0 := by
  let _inst2 : Language.empty.Structure (Fin 2) := emptyStr 2
  rw [GenHornFormula.realize_def]
  change ¬ evalPrefix ![SOQuantifier.all, SOQuantifier.ex] ![1, 2]
    (fun R => ∀ C ∈ prop1CounterexampleFormula.clauses, C.Holds R Fin.elim0)
  simp only [evalPrefix_succ, evalPrefix_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  intro h
  have hEx := h {t : Fin 1 → Fin 2 | t 0 = 0}
  obtain ⟨R, hR⟩ := hEx
  simp only [prop1CounterexampleFormula] at hR
  have hc1 := hR _ (List.Mem.head _) ![0, 1]
    (by
      intro α hα
      cases hα with
      | head =>
        rw [RevisedAtom.holds_ofAtom]
        change (0 : Fin 2) = 0
        rfl
      | tail _ h => cases h)
    (by simp) (by simp)
  have hc2 := hR _ (List.Mem.tail _ (List.Mem.head _)) ![0, 1]
    (by
      intro α hα
      cases hα with
      | head =>
        rw [RevisedAtom.holds_ofAtom]
        exact hc1
      | tail _ h => cases h)
    (by simp) (by simp)
  change (1 : Fin 2) = 0 at hc2
  exact absurd hc2 (by decide)

/-- **Counterexample to the literal guard restriction of Proposition 1**
(`revisedhorn.tex:396-397`): Without allowing newly introduced equality/inequality literals in the
output guards, there exists a `GenHornFormula` with no `lits` and no `soGuards`
(`∀ P ∃ R ∀ x ∀ y, (P x → R x y) ∧ (R x y → P y)`) that is not equivalent on finite structures to
any existential `GenHornFormula` with no `lits` and no `soGuards`. -/
theorem prop1_literal_counterexample :
    ∃ Φ : GenHornFormula Language.empty 0,
      (∀ C ∈ Φ.clauses, C.lits = [] ∧ C.soGuards = []) ∧
      ∀ Ψ : GenHornFormula Language.empty 0,
        Ψ.IsExistential →
        (∀ C ∈ Ψ.clauses, C.lits = [] ∧ C.soGuards = []) →
        ∃ (M : Type) (_ : Language.empty.Structure M) (_ : Finite M),
          ¬ (Φ.Realize (M := M) Fin.elim0 ↔ Ψ.Realize (M := M) Fin.elim0) := by
  refine ⟨prop1CounterexampleFormula, ?_, fun Ψ hEx hNoGuards => ?_⟩
  · intro C hC
    cases hC with
    | head => exact ⟨rfl, rfl⟩
    | tail _ hC =>
      cases hC with
      | head => exact ⟨rfl, rfl⟩
      | tail _ h => cases h
  · let inst1 : Language.empty.Structure (Fin 1) := emptyStr 1
    let inst2 : Language.empty.Structure (Fin 2) := emptyStr 2
    by_cases h1 : Ψ.Realize (M := Fin 1) Fin.elim0
    · -- Pull back the witness on `Fin 1` to `Fin 2` along `f : Fin 2 → Fin 1 := fun _ => 0`.
      refine ⟨Fin 2, inst2, inferInstance, ?_⟩
      intro heq
      have h2 : Ψ.Realize (M := Fin 2) Fin.elim0 := by
        rw [GenHornFormula.Realize, evalPrefix_ex_iff hEx] at h1 ⊢
        obtain ⟨R, hR⟩ := h1
        let f : Fin 2 → Fin 1 := fun _ => 0
        refine ⟨fun i => {t | f ∘ t ∈ R i}, fun C hC x hbody _ _ => ?_⟩
        have hC' := hR C hC (fun j => f (x j))
        have hbody' : ∀ α ∈ C.body, α.Holds R (Sum.elim Fin.elim0 (fun j => f (x j))) := by
          intro α hα u
          have hu := hbody α hα (fun _ => (0 : Fin 2))
          have hterm : ∀ {β : Type} (t : Language.empty.Term β)
              (v₁ : β → Fin 2) (v₂ : β → Fin 1),
              (∀ b, f (v₁ b) = v₂ b) → f (t.realize v₁) = t.realize v₂ := by
            intro β t v₁ v₂ hv
            cases t with
            | var b => exact hv b
            | func fn _ => exact fn.elim
          have htu :
              (fun j => (α.args j).realize (Sum.elim (Sum.elim Fin.elim0 (fun j => f (x j))) u)) =
              f ∘ (fun j => (α.args j).realize (Sum.elim (Sum.elim Fin.elim0 x) (fun _ => 0))) := by
            funext j
            exact (hterm (α.args j)
              (Sum.elim (Sum.elim Fin.elim0 x) (fun _ => 0))
              (Sum.elim (Sum.elim Fin.elim0 (fun j => f (x j))) u)
              fun s => by
                cases s with
                | inl s' =>
                  cases s' with
                  | inl i => exact i.elim0
                  | inr _ => rfl
                | inr _ => exact Subsingleton.elim _ _).symm
          change (fun j => _) ∈ R α.rel
          rw [htu]
          exact hu
        have hlits : ∀ l ∈ C.lits, l.Realize (Sum.elim Fin.elim0 (fun j => f (x j))) := by
          rw [(hNoGuards C hC).1]; simp
        have hso : ∀ β ∈ C.soGuards,
            β.Realize Operator.RelEnv.empty (Sum.elim Fin.elim0 (fun j => f (x j))) := by
          rw [(hNoGuards C hC).2]; simp
        have hhead := hC' hbody' hlits hso
        cases hh : C.head with
        | none =>
          rw [hh] at hhead
          exact hhead
        | some h =>
          rw [hh] at hhead
          change (fun j => f ((h.args j).realize (Sum.elim Fin.elim0 x))) ∈ R h.rel
          have htu : (fun j => f ((h.args j).realize (Sum.elim Fin.elim0 x))) =
              (fun j => (h.args j).realize (Sum.elim Fin.elim0 (fun j => f (x j)))) := by
            funext j
            cases ht : h.args j with
            | var s =>
              cases s with
              | inl i => exact i.elim0
              | inr _ => rfl
            | func fn _ => exact fn.elim
          rw [htu]
          simpa [hh, RelAtom.holds_def] using hhead
      exact prop1Counterexample_not_fin2 (heq.mpr h2)
    · refine ⟨Fin 1, inst1, inferInstance, ?_⟩
      intro heq
      exact h1 (heq.mp prop1Counterexample_fin1)

/-! ### Clause expansion and intersection helpers for Proposition 1 -/

section EliminateUniversalHelpers

variable {L : Language.{u, v}} {free : ℕ}

/-- A literal is a pure equality or inequality literal (`t₁ = t₂` or `t₁ ≠ t₂`). -/
@[expose]
def Literal.IsEqOrNe {α : Type} (l : Literal L α) : Prop :=
  ∃ t₁ t₂ : L.Term α, l.atom = .equal t₁ t₂

/-- Guard-preservation predicate for repaired Proposition 1: every `soGuard` is a relabeling of
some original `soGuard`, and every `lit` is either a relabeling of some original `lit` or an
equality/inequality literal. -/
@[expose]
def GuardsFrom (Φ Ψ : GenHornFormula L free) : Prop :=
  (∀ C' ∈ Ψ.clauses, ∀ β' ∈ C'.soGuards,
    ∃ C ∈ Φ.clauses, ∃ β ∈ C.soGuards, ∃ f : Fin C.width → Fin C'.width,
      β' = β.relabel (Sum.map id f)) ∧
  (∀ C' ∈ Ψ.clauses, ∀ l' ∈ C'.lits,
    l'.IsEqOrNe ∨
      ∃ C ∈ Φ.clauses, ∃ l ∈ C.lits, ∃ f : Fin C.width → Fin C'.width,
        l' = l.relabel (Sum.map id f))

private theorem formula_relabel_eq_map {α β : Type} (f : α → β) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      BoundedFormula.castLE (Nat.le_of_eq (Nat.zero_add n))
        (BoundedFormula.relabel (Sum.inl ∘ f) φ) =
      φ.mapTermRel (fun _ t => t.relabel (Sum.map f id)) (fun _ => id) fun _ => id
  | _, .falsum => rfl
  | _, .equal t₁ t₂ => by
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.castLE,
      Term.relabel_relabel]
    congr 2 <;> funext x <;> cases x with
    | inl a => rfl
    | inr i => exact congrArg Sum.inr (Fin.ext (by simp))
  | _, .rel r ts => by
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.castLE,
      BoundedFormula.rel.injEq, heq_eq_eq, true_and]
    funext j; dsimp only [Function.comp_apply]; rw [Term.relabel_relabel]
    congr 1; funext x; cases x with
    | inl a => rfl
    | inr i => exact congrArg Sum.inr (Fin.ext (by simp))
  | _, .imp φ ψ => by
    rw [BoundedFormula.relabel_imp, BoundedFormula.castLE, BoundedFormula.mapTermRel]
    exact congrArg₂ BoundedFormula.imp (formula_relabel_eq_map f φ) (formula_relabel_eq_map f ψ)
  | _, .all φ => by
    rw [BoundedFormula.relabel_all, BoundedFormula.castLE, BoundedFormula.mapTermRel]
    exact congrArg BoundedFormula.all (formula_relabel_eq_map f φ)

private theorem formula_relabel_id {α : Type} (φ : L.Formula α) : φ.relabel id = φ := by
  have h0 := formula_relabel_eq_map (L := L) (id : α → α) φ
  simp only [Formula.relabel, BoundedFormula.castLE_rfl] at h0 ⊢
  rw [h0]
  have htr : (fun (k : ℕ) (t : L.Term (α ⊕ Fin k)) =>
      t.relabel (Sum.map (id : α → α) (id : Fin k → Fin k))) = fun _ => id := by
    funext k t; simp [Sum.map_id_id]
  rw [htr, BoundedFormula.mapTermRel_id_id_id]

private theorem formula_relabel_comp {α β γ : Type}
    (f : α → β) (g : β → γ) (φ : L.Formula α) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  have h1 := formula_relabel_eq_map (L := L) f φ
  have h2 := formula_relabel_eq_map (L := L) g (φ.relabel f)
  have h3 := formula_relabel_eq_map (L := L) (g ∘ f) φ
  simp only [Formula.relabel, BoundedFormula.castLE_rfl] at h1 h2 h3 ⊢
  rw [h2, h1, BoundedFormula.mapTermRel_mapTermRel, h3]
  congr 1
  funext k t
  change Term.relabel (Sum.map g id) (Term.relabel (Sum.map f id) t) =
    Term.relabel (Sum.map (g ∘ f) id) t
  rw [Term.relabel_relabel]
  congr 1; funext x; cases x <;> rfl

theorem soFormula_relabel_id {Γ : List ℕ} {α : Type} (φ : SOFormula L Γ α) :
    φ.relabel id = φ := by
  induction φ with
  | ofFO φ => exact congrArg SOFormula.ofFO (formula_relabel_id φ)
  | rel rv args =>
    rw [SOFormula.relabel_rel]
    congr 1; funext j; simp
  | neg φ ih => rw [SOFormula.relabel_neg, ih]
  | conj φ ψ ih₁ ih₂ => rw [SOFormula.relabel_conj, ih₁, ih₂]
  | ex φ ih =>
    rw [SOFormula.relabel_ex, Option.map_id, ih]
  | exRel k φ ih => rw [SOFormula.relabel_exRel, ih]

theorem literal_relabel_id {α : Type} (l : Literal L α) : l.relabel id = l := by
  cases l with
  | mk pos atom =>
    cases atom with
    | equal t₁ t₂ => simp [Literal.relabel_mk, AtomFormula.relabel_equal]
    | rel r args =>
      simp only [Literal.relabel_mk, AtomFormula.relabel_rel, Literal.mk.injEq, true_and,
        AtomFormula.rel.injEq, heq_eq_eq, true_and]
      funext j; simp

theorem soFormula_relabel_comp {Γ : List ℕ} {α β γ : Type}
    (f : α → β) (g : β → γ) (φ : SOFormula L Γ α) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  induction φ generalizing β γ with
  | ofFO φ => exact congrArg SOFormula.ofFO (formula_relabel_comp f g φ)
  | rel rv args =>
    rw [SOFormula.relabel_rel, SOFormula.relabel_rel, SOFormula.relabel_rel]
    congr 1; funext j; exact Term.relabel_relabel _ _ _
  | neg φ ih => rw [SOFormula.relabel_neg, SOFormula.relabel_neg, SOFormula.relabel_neg, ih]
  | conj φ ψ ih₁ ih₂ =>
    rw [SOFormula.relabel_conj, SOFormula.relabel_conj, SOFormula.relabel_conj, ih₁, ih₂]
  | ex φ ih =>
    rw [SOFormula.relabel_ex, SOFormula.relabel_ex, SOFormula.relabel_ex, ih]
    congr 2; funext o; cases o <;> rfl
  | exRel k φ ih =>
    rw [SOFormula.relabel_exRel, SOFormula.relabel_exRel, SOFormula.relabel_exRel, ih]

theorem literal_relabel_comp {α β γ : Type}
    (f : α → β) (g : β → γ) (l : Literal L α) :
    (l.relabel f).relabel g = l.relabel (g ∘ f) := by
  cases l with
  | mk pos atom =>
    cases atom with
    | equal t₁ t₂ =>
      simp [Literal.relabel_mk, AtomFormula.relabel_equal, Term.relabel_relabel]
    | rel r args =>
      simp only [Literal.relabel_mk, AtomFormula.relabel_rel, Literal.mk.injEq, true_and,
        AtomFormula.rel.injEq, heq_eq_eq, true_and]
      funext j; exact Term.relabel_relabel _ _ _

theorem literal_isEqOrNe_relabel {α β : Type} (f : α → β) {l : Literal L α}
    (h : l.IsEqOrNe) : (l.relabel f).IsEqOrNe := by
  obtain ⟨t₁, t₂, ht⟩ := h
  refine ⟨t₁.relabel f, t₂.relabel f, ?_⟩
  cases l with
  | mk pos atom =>
    dsimp only at ht
    subst ht
    rw [Literal.relabel_mk, AtomFormula.relabel_equal]

theorem sum_map_id_id {α β : Type} : Sum.map (id : α → α) (id : β → β) = id := by
  funext s; cases s <;> rfl

theorem guardsFrom_refl (Φ : GenHornFormula L free) : GuardsFrom Φ Φ :=
  ⟨fun C hC β hβ => ⟨C, hC, β, hβ, id, by rw [sum_map_id_id, soFormula_relabel_id]⟩,
   fun C hC l hl => .inr ⟨C, hC, l, hl, id, by rw [sum_map_id_id, literal_relabel_id]⟩⟩

theorem guardsFrom_trans {Φ₁ Φ₂ Φ₃ : GenHornFormula L free}
    (h₁₂ : GuardsFrom Φ₁ Φ₂) (h₂₃ : GuardsFrom Φ₂ Φ₃) : GuardsFrom Φ₁ Φ₃ := by
  refine ⟨fun C₃ hC₃ β₃ hβ₃ => ?_, fun C₃ hC₃ l₃ hl₃ => ?_⟩
  · obtain ⟨C₂, hC₂, β₂, hβ₂, f₂, rfl⟩ := h₂₃.1 C₃ hC₃ β₃ hβ₃
    obtain ⟨C₁, hC₁, β₁, hβ₁, f₁, rfl⟩ := h₁₂.1 C₂ hC₂ β₂ hβ₂
    refine ⟨C₁, hC₁, β₁, hβ₁, f₂ ∘ f₁, ?_⟩
    rw [soFormula_relabel_comp]
    congr 1; funext s; cases s <;> rfl
  · rcases h₂₃.2 C₃ hC₃ l₃ hl₃ with heq | ⟨C₂, hC₂, l₂, hl₂, f₂, rfl⟩
    · exact .inl heq
    · rcases h₁₂.2 C₂ hC₂ l₂ hl₂ with heq | ⟨C₁, hC₁, l₁, hl₁, f₁, rfl⟩
      · exact .inl (literal_isEqOrNe_relabel _ heq)
      · refine .inr ⟨C₁, hC₁, l₁, hl₁, f₂ ∘ f₁, ?_⟩
        rw [literal_relabel_comp]
        congr 1; funext s; cases s <;> rfl

variable [IsRelOrConst L]

/-- Classify a term over `α ⊕ Fin b` in a relational-and-constant language as either a bound
variable `k : Fin b` or a term over `α` independent of `Fin b`. -/
def splitBoundTerm {α : Type} {b : ℕ} (t : L.Term (α ⊕ Fin b)) : Fin b ⊕ L.Term α :=
  match t with
  | .var (.inr k) => .inl k
  | .var (.inl a) => .inr (.var a)
  | .func (l := 0) c _ => .inr (.func c Fin.elim0)
  | .func (l := _ + 1) f _ => (IsRelOrConst.empty_fun _).elim f

theorem realize_splitBoundTerm {M : Type w} [L.Structure M] {α : Type} {b : ℕ}
    (t : L.Term (α ⊕ Fin b)) (v : α → M) (u : Fin b → M) :
    t.realize (Sum.elim v u) =
      match splitBoundTerm (L := L) t with
      | .inl k => u k
      | .inr t' => t'.realize v := by
  cases t with
  | var s => cases s <;> rfl
  | func f ts =>
    rename_i n
    cases n with
    | zero =>
      simp only [splitBoundTerm, Term.realize_func]
      congr 1; funext i; exact i.elim0
    | succ m => exact (IsRelOrConst.empty_fun m).elim f

/-- For a positive-arity `p`, the finite list of inequality literals whose disjunction is
equivalent to `∀ u : Fin b → M, (fun j => (args j).realize (Sum.elim v u)) ≠ y`. -/
def neDisjuncts {α : Type} {p b : ℕ} (args : Fin p → L.Term (α ⊕ Fin b))
    (y : Fin p → L.Term α) : List (Literal L α) :=
  let freeDisj := (List.finRange p).filterMap fun j =>
    match splitBoundTerm (L := L) (args j) with
    | .inl _ => none
    | .inr t' => some (Literal.ne t' (y j))
  let pairDisj := (List.finRange p).flatMap fun j₁ =>
    (List.finRange p).filterMap fun j₂ =>
      match splitBoundTerm (L := L) (args j₁), splitBoundTerm (L := L) (args j₂) with
      | .inl k₁, .inl k₂ => if k₁ = k₂ then some (Literal.ne (y j₁) (y j₂)) else none
      | _, _ => none
  freeDisj ++ pairDisj

theorem neDisjuncts_isEqOrNe {α : Type} {p b : ℕ} (args : Fin p → L.Term (α ⊕ Fin b))
    (y : Fin p → L.Term α) {l : Literal L α} (hl : l ∈ neDisjuncts args y) : l.IsEqOrNe := by
  simp only [neDisjuncts, List.mem_append, List.mem_filterMap, List.mem_flatMap,
    List.mem_finRange, true_and] at hl
  rcases hl with ⟨j, hj⟩ | ⟨j₁, j₂, hj⟩
  · cases h : splitBoundTerm (L := L) (args j) with
    | inl _ => simp [h] at hj
    | inr t' =>
      simp only [h, Option.some.injEq] at hj
      subst hj
      exact ⟨t', y j, rfl⟩
  · cases h₁ : splitBoundTerm (L := L) (args j₁) with
    | inr _ => simp [h₁] at hj
    | inl k₁ =>
      cases h₂ : splitBoundTerm (L := L) (args j₂) with
      | inr _ => simp [h₁, h₂] at hj
      | inl k₂ =>
        simp only [h₁, h₂] at hj
        split_ifs at hj
        simp only [Option.some.injEq] at hj
        subst hj
        exact ⟨y j₁, y j₂, rfl⟩

theorem realize_neDisjuncts {M : Type w} [L.Structure M] {α : Type} {p b : ℕ}
    (hp : 0 < p) (args : Fin p → L.Term (α ⊕ Fin b)) (y : Fin p → L.Term α) (v : α → M) :
    (∃ l ∈ neDisjuncts args y, l.Realize v) ↔
      ∀ u : Fin b → M,
        (fun j => (args j).realize (Sum.elim v u)) ≠ (fun j => (y j).realize v) := by
  classical
  rw [← not_iff_not, not_forall]
  simp only [not_exists, not_not]
  constructor
  · intro h
    have hfree : ∀ j : Fin p, ∀ t', splitBoundTerm (L := L) (args j) = .inr t' →
        t'.realize v = (y j).realize v := by
      intro j t' hj
      by_contra hne
      have hmem : Literal.ne t' (y j) ∈ neDisjuncts args y := by
        simp only [neDisjuncts, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
        exact .inl ⟨j, by simp [hj]⟩
      exact False.elim (h _ ⟨hmem, hne⟩)
    have hpair : ∀ j₁ j₂ : Fin p, ∀ k, splitBoundTerm (L := L) (args j₁) = .inl k →
        splitBoundTerm (L := L) (args j₂) = .inl k → (y j₁).realize v = (y j₂).realize v := by
      intro j₁ j₂ k h₁ h₂
      by_contra hne
      have hmem : Literal.ne (y j₁) (y j₂) ∈ neDisjuncts args y := by
        simp only [neDisjuncts, List.mem_append, List.mem_flatMap, List.mem_filterMap,
          List.mem_finRange, true_and]
        exact .inr ⟨j₁, j₂, by simp [h₁, h₂]⟩
      exact False.elim (h _ ⟨hmem, hne⟩)
    let defaultM : M := (y ⟨0, hp⟩).realize v
    let u : Fin b → M := fun k =>
      if hex : ∃ j : Fin p, splitBoundTerm (L := L) (args j) = .inl k then
        (y hex.choose).realize v
      else defaultM
    refine ⟨u, funext fun j => ?_⟩
    rw [realize_splitBoundTerm]
    cases hj : splitBoundTerm (L := L) (args j) with
    | inr t' => exact hfree j t' hj
    | inl k =>
      have hex : ∃ j' : Fin p, splitBoundTerm (L := L) (args j') = .inl k := ⟨j, hj⟩
      simp only [u, hex, ↓reduceDIte]
      exact hpair hex.choose j k hex.choose_spec hj
  · rintro ⟨u, hu⟩ l ⟨hl, hreal⟩
    simp only [neDisjuncts, List.mem_append, List.mem_filterMap, List.mem_flatMap,
      List.mem_finRange, true_and] at hl
    rcases hl with ⟨j, hj⟩ | ⟨j₁, j₂, hj⟩
    · cases hsp : splitBoundTerm (L := L) (args j) with
      | inl _ => simp [hsp] at hj
      | inr t' =>
        simp only [hsp, Option.some.injEq] at hj
        subst hj
        have hju := congrFun hu j
        rw [realize_splitBoundTerm, hsp] at hju
        rw [Literal.realize_ne] at hreal
        exact hreal hju
    · cases h₁ : splitBoundTerm (L := L) (args j₁) with
      | inr _ => simp [h₁] at hj
      | inl k₁ =>
        cases h₂ : splitBoundTerm (L := L) (args j₂) with
        | inr _ => simp [h₁, h₂] at hj
        | inl k₂ =>
          simp only [h₁, h₂] at hj
          split_ifs at hj with hk
          subst hk
          simp only [Option.some.injEq] at hj
          subst hj
          have hj₁ := congrFun hu j₁
          have hj₂ := congrFun hu j₂
          rw [realize_splitBoundTerm, h₁] at hj₁
          rw [realize_splitBoundTerm, h₂] at hj₂
          rw [Literal.realize_ne] at hreal
          exact hreal (hj₁.symm.trans hj₂)

/-- Expand a list of literal-disjunctions `D₁, …, D_r` by distributing over the antecedent of a
clause `C`, producing one clause per choice of one literal from each `D_i`. -/
def expandDisjs {V : Type} {ar : V → ℕ} {width : ℕ}
    (body : List (RevisedAtom L ar (Fin free ⊕ Fin width)))
    (lits : List (Literal L (Fin free ⊕ Fin width)))
    (soGuards : List (SOFormula L [] (Fin free ⊕ Fin width)))
    (head : Option (RelAtom L ar (Fin free ⊕ Fin width))) :
    List (List (Literal L (Fin free ⊕ Fin width))) → List (GenHornClause L ar free)
  | [] => [⟨width, body, lits, soGuards, head⟩]
  | D :: rest => D.flatMap fun l => expandDisjs body (l :: lits) soGuards head rest

omit [IsRelOrConst L] in
theorem holds_expandDisjs {M : Type w} [L.Structure M] {V : Type} {ar : V → ℕ} {width : ℕ}
    (body : List (RevisedAtom L ar (Fin free ⊕ Fin width)))
    (lits : List (Literal L (Fin free ⊕ Fin width)))
    (soGuards : List (SOFormula L [] (Fin free ⊕ Fin width)))
    (head : Option (RelAtom L ar (Fin free ⊕ Fin width)))
    (disjs : List (List (Literal L (Fin free ⊕ Fin width))))
    (R : RelInterp ar M) (a : Fin free → M) :
    (∀ C ∈ expandDisjs body lits soGuards head disjs, C.Holds R a) ↔
      ∀ x : Fin width → M,
        (∀ α ∈ body, α.Holds R (Sum.elim a x)) →
        (∀ l ∈ lits, l.Realize (Sum.elim a x)) →
        (∀ D ∈ disjs, ∃ l ∈ D, l.Realize (Sum.elim a x)) →
        (∀ β ∈ soGuards, β.Realize Operator.RelEnv.empty (Sum.elim a x)) →
        head.elim False (fun h => h.Holds R (Sum.elim a x)) := by
  induction disjs generalizing lits with
  | nil =>
    simp only [expandDisjs, List.mem_singleton, forall_eq, GenHornClause.Holds, List.not_mem_nil,
      false_implies, implies_true, forall_const]
  | cons D rest ih =>
    simp only [expandDisjs, List.mem_flatMap, forall_exists_index, and_imp]
    constructor
    · intro h x hbody hlits hdisjs hso
      obtain ⟨l, hlD, hl⟩ := hdisjs D (by simp)
      exact (ih (l :: lits)).1 (fun C hC => h C l hlD hC) x hbody
        (fun l' hl' => by
          simp only [List.mem_cons] at hl'
          rcases hl' with rfl | hl'
          · exact hl
          · exact hlits l' hl')
        (fun D' hD' => hdisjs D' (by simp [hD'])) hso
    · intro h C l hlD hC
      refine (ih (l :: lits)).2 (fun x hbody hlits hrest hso => ?_) C hC
      exact h x hbody (fun l' hl' => hlits l' (by simp [hl']))
        (fun D' hD' => by
          simp only [List.mem_cons] at hD'
          rcases hD' with rfl | hD'
          · exact ⟨l, hlD, hlits l (by simp)⟩
          · exact hrest D' hD')
        hso

omit [IsRelOrConst L] in
theorem expandDisjs_isAtomicBody {V : Type} {ar : V → ℕ} {width : ℕ}
    {body : List (RevisedAtom L ar (Fin free ⊕ Fin width))}
    {lits : List (Literal L (Fin free ⊕ Fin width))}
    {soGuards : List (SOFormula L [] (Fin free ⊕ Fin width))}
    {head : Option (RelAtom L ar (Fin free ⊕ Fin width))}
    {disjs : List (List (Literal L (Fin free ⊕ Fin width)))}
    (hbody : ∀ α ∈ body, α.IsAtomic)
    {C : GenHornClause L ar free} (hC : C ∈ expandDisjs body lits soGuards head disjs) :
    C.IsAtomicBody := by
  induction disjs generalizing lits with
  | nil => simp only [expandDisjs, List.mem_singleton] at hC; subst hC; exact hbody
  | cons D rest ih =>
    simp only [expandDisjs, List.mem_flatMap] at hC
    obtain ⟨_, _, hC'⟩ := hC
    exact ih hC'

omit [IsRelOrConst L] in
theorem expandDisjs_lits_mem {V : Type} {ar : V → ℕ} {width : ℕ}
    {body : List (RevisedAtom L ar (Fin free ⊕ Fin width))}
    {lits : List (Literal L (Fin free ⊕ Fin width))}
    {soGuards : List (SOFormula L [] (Fin free ⊕ Fin width))}
    {head : Option (RelAtom L ar (Fin free ⊕ Fin width))}
    {disjs : List (List (Literal L (Fin free ⊕ Fin width)))}
    {P : ∀ {w}, Literal L (Fin free ⊕ Fin w) → Prop}
    (hlits : ∀ l ∈ lits, P l) (hdisjs : ∀ D ∈ disjs, ∀ l ∈ D, P l)
    {C : GenHornClause L ar free} (hC : C ∈ expandDisjs body lits soGuards head disjs) :
    ∀ l ∈ C.lits, P l := by
  induction disjs generalizing lits with
  | nil => simp only [expandDisjs, List.mem_singleton] at hC; subst hC; exact hlits
  | cons D rest ih =>
    simp only [expandDisjs, List.mem_flatMap] at hC
    obtain ⟨l₀, hlD, hC'⟩ := hC
    refine ih (fun l' hl' => ?_) (fun D' hD' => hdisjs D' (by simp [hD'])) hC'
    simp only [List.mem_cons] at hl'
    rcases hl' with hEq | hl'
    · rw [hEq]; exact hdisjs D (by simp) l₀ hlD
    · exact hlits l' hl'

omit [IsRelOrConst L] in
theorem expandDisjs_soGuards_mem {V : Type} {ar : V → ℕ} {width : ℕ}
    {body : List (RevisedAtom L ar (Fin free ⊕ Fin width))}
    {lits : List (Literal L (Fin free ⊕ Fin width))}
    {soGuards : List (SOFormula L [] (Fin free ⊕ Fin width))}
    {head : Option (RelAtom L ar (Fin free ⊕ Fin width))}
    {disjs : List (List (Literal L (Fin free ⊕ Fin width)))}
    {P : ∀ {w}, SOFormula L [] (Fin free ⊕ Fin w) → Prop}
    (hso : ∀ β ∈ soGuards, P β)
    {C : GenHornClause L ar free} (hC : C ∈ expandDisjs body lits soGuards head disjs) :
    ∀ β ∈ C.soGuards, P β := by
  induction disjs generalizing lits with
  | nil => simp only [expandDisjs, List.mem_singleton] at hC; subst hC; exact hso
  | cons D rest ih =>
    simp only [expandDisjs, List.mem_flatMap] at hC
    obtain ⟨_, _, hC'⟩ := hC
    exact ih hC'

/-- Reindex a generalized Horn clause along a relation-variable map `f : V₁ → V₂` preserving
arities. -/
@[expose, reducible]
def mapClauseRel {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (C : GenHornClause L ar₁ free) : GenHornClause L ar₂ free where
  width := C.width
  body := C.body.map fun α =>
    ⟨α.bound, f α.rel, fun j => α.args (Fin.cast (hf α.rel) j)⟩
  lits := C.lits
  soGuards := C.soGuards
  head := C.head.map fun h =>
    ⟨f h.rel, fun j => h.args (Fin.cast (hf h.rel) j)⟩

omit [IsRelOrConst L] in
theorem mapClauseRel_width {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (C : GenHornClause L ar₁ free) :
    (mapClauseRel f hf C).width = C.width := rfl

omit [IsRelOrConst L] in
theorem mapClauseRel_body {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (C : GenHornClause L ar₁ free) :
    (mapClauseRel f hf C).body = C.body.map fun α =>
      ⟨α.bound, f α.rel, fun j => α.args (Fin.cast (hf α.rel) j)⟩ := rfl

omit [IsRelOrConst L] in
theorem mapClauseRel_lits {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (C : GenHornClause L ar₁ free) :
    (mapClauseRel f hf C).lits = C.lits := rfl

omit [IsRelOrConst L] in
theorem mapClauseRel_soGuards {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (C : GenHornClause L ar₁ free) :
    (mapClauseRel f hf C).soGuards = C.soGuards := rfl

omit [IsRelOrConst L] in
theorem mapClauseRel_head {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i) (C : GenHornClause L ar₁ free) :
    (mapClauseRel f hf C).head = C.head.map fun h =>
      ⟨f h.rel, fun j => h.args (Fin.cast (hf h.rel) j)⟩ := rfl

omit [IsRelOrConst L] in
theorem holds_mapClauseRel {M : Type w} [L.Structure M]
    {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ i, ar₂ (f i) = ar₁ i)
    (C : GenHornClause L ar₁ free) (R : RelInterp ar₂ M) (a : Fin free → M) :
    (mapClauseRel f hf C).Holds R a ↔
      C.Holds (fun i => {t | t ∘ Fin.cast (hf i) ∈ R (f i)}) a := by
  unfold GenHornClause.Holds mapClauseRel
  refine forall_congr' fun x => imp_congr ?_ (imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun α _ => Iff.rfl
  · cases C.head <;> rfl

/-- Dependent sum elimination for `RelInterp`. -/
@[expose]
def relElim {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} {M : Type w}
    (R₁ : RelInterp ar₁ M) (R₂ : RelInterp ar₂ M) : RelInterp (Sum.elim ar₁ ar₂) M
  | .inl i => R₁ i
  | .inr j => R₂ j

@[simp]
theorem relElim_inl {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} {M : Type w}
    (R₁ : RelInterp ar₁ M) (R₂ : RelInterp ar₂ M) (i : V₁) :
    relElim R₁ R₂ (.inl i) = R₁ i := rfl

@[simp]
theorem relElim_inr {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} {M : Type w}
    (R₁ : RelInterp ar₁ M) (R₂ : RelInterp ar₂ M) (j : V₂) :
    relElim R₁ R₂ (.inr j) = R₂ j := rfl

omit [IsRelOrConst L] in
/-- Core intersection lemma (Proposition 1 proof, `revisedhorn.tex:419-475`):
fixing outer relations `U`, a prefix `∀ P ∃ R₁ ⋯ ∃ Rₘ` over generalized revised Horn clauses holds
iff it holds for every `P = {z | z ≠ y}` and for `P = Set.univ`. -/
theorem forall_exists_horn_iff_coatom_and_univ {M : Type w} [L.Structure M]
    {d m p : ℕ} {arU : Fin d → ℕ} {arR : Fin m → ℕ}
    (clauses : List (GenHornClause L (Sum.elim arU (Sum.elim (fun _ : Unit => p) arR)) free))
    (U : RelInterp arU M) (a : Fin free → M) :
    (∀ P : Set (Fin p → M), ∃ R : RelInterp arR M,
      ∀ C ∈ clauses, C.Holds (relElim U (relElim (fun _ => P) R)) a) ↔
    (∀ y : Fin p → M, ∃ R : RelInterp arR M,
      ∀ C ∈ clauses, C.Holds (relElim U (relElim (fun _ => {z | z ≠ y}) R)) a) ∧
    (∃ R : RelInterp arR M,
      ∀ C ∈ clauses, C.Holds (relElim U (relElim (fun _ => Set.univ) R)) a) := by
  constructor
  · intro h
    exact ⟨fun y => h {z | z ≠ y}, h Set.univ⟩
  · rintro ⟨hco, huniv⟩ P
    by_cases hP : P = Set.univ
    · subst hP; exact huniv
    · have hex : ∃ y : Fin p → M, y ∉ P := by
        by_contra hne
        push Not at hne
        exact hP (Set.eq_univ_iff_forall.mpr hne)
      choose Rco hRco using hco
      let RP : RelInterp arR M := fun j => ⋂ y : {y // y ∉ P}, Rco y.1 j
      refine ⟨RP, fun C hC x hbody hlits hso => ?_⟩
      have hle : ∀ y : {y // y ∉ P},
          relElim U (relElim (fun (_ : Unit) => P) RP) ≤
          relElim U (relElim (fun (_ : Unit) => {z | z ≠ y.1}) (Rco y.1)) := by
        intro y i
        cases i with
        | inl i => exact le_rfl
        | inr s =>
          cases s with
          | inl u => intro z hz hzy; exact y.2 (hzy ▸ hz)
          | inr j => intro z hz; exact Set.mem_iInter.mp hz y
      have hhead_all : ∀ y : {y // y ∉ P},
          C.head.elim False (fun h =>
            h.Holds (relElim U (relElim (fun _ => {z | z ≠ y.1}) (Rco y.1)))
              (Sum.elim a x)) :=
        fun y => hRco y.1 C hC x (fun α hα => (hbody α hα).mono (hle y)) hlits hso
      cases hh : C.head with
      | none =>
        obtain ⟨y₀, hy₀⟩ := hex
        have := hhead_all ⟨y₀, hy₀⟩
        rw [hh] at this
        exact this
      | some h =>
        rcases h with ⟨rel, args⟩
        cases rel with
        | inl i =>
          obtain ⟨y₀, hy₀⟩ := hex
          have := hhead_all ⟨y₀, hy₀⟩
          rw [hh] at this
          simpa [RelAtom.holds_def, relElim_inl] using this
        | inr s =>
          cases s with
          | inl u =>
            simp only [Option.elim_some, RelAtom.holds_def, relElim_inr, relElim_inl]
            by_contra hnot
            have := hhead_all ⟨_, hnot⟩
            rw [hh] at this
            simp only [Option.elim_some, RelAtom.holds_def, relElim_inr, relElim_inl] at this
            exact this rfl
          | inr j =>
            simp only [Option.elim_some, RelAtom.holds_def, relElim_inr]
            refine Set.mem_iInter.mpr fun y => ?_
            have := hhead_all y
            rw [hh] at this
            simpa [RelAtom.holds_def, relElim_inr] using this

/-- Reindex `evalPrefix` along `finCongr`. -/
theorem evalPrefix_finCongr {M : Type w} {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (q : Fin N₂ → SOQuantifier) (ar : Fin N₂ → ℕ) (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔
      evalPrefix (q ∘ finCongr h) (ar ∘ finCongr h) (fun (R : RelInterp (ar ∘ finCongr h) M) =>
        P (fun i => cast (congrArg (fun n => Set (Fin n → M)) (by simp))
          (R ((finCongr h).symm i)))) := by
  subst h; rfl

private theorem evalPrefix_heq_congr {M : Type w} {n : ℕ}
    {q₁ q₂ : Fin n → SOQuantifier} {ar₁ ar₂ : Fin n → ℕ}
    (hq : q₁ = q₂) (har : ar₁ = ar₂)
    {P₁ : RelInterp ar₁ M → Prop} {P₂ : RelInterp ar₂ M → Prop}
    (hP : ∀ R₁ R₂, (∀ i, HEq (R₁ i) (R₂ i)) → (P₁ R₁ ↔ P₂ R₂)) :
    evalPrefix q₁ ar₁ P₁ ↔ evalPrefix q₂ ar₂ P₂ := by
  subst hq; subst har
  exact evalPrefix_congr fun R => hP R R fun _ => HEq.rfl

private theorem cast_heq_left {α β γ : Type w} {h : α = β} {a : α} {b : γ} (hab : HEq a b) :
    HEq (cast h a) b :=
  (cast_heq h a).trans hab

private theorem cast_heq_right {α β γ : Type w} {h : β = γ} {a : α} {b : β} (hab : HEq a b) :
    HEq a (cast h b) :=
  hab.trans (cast_heq h b).symm

private theorem relInterp_heq {V : Type} {ar : V → ℕ} {M : Type w}
    (R : RelInterp ar M) {i j : V} (hij : i = j) : HEq (R i) (R j) := by
  subst hij; rfl

private theorem fin_cons_heq_zero {d : ℕ} {β : Fin (d + 1) → Sort*}
    (x : β 0) (f : ∀ i : Fin d, β i.succ) {k : Fin (d + 1)} (hk : k = 0) :
    HEq (Fin.cons (α := β) x f k) x := by
  subst hk; rw [Fin.cons_zero]

private theorem fin_cons_heq_succ {d : ℕ} {β : Fin (d + 1) → Sort*}
    (x : β 0) (f : ∀ i : Fin d, β i.succ) {k : Fin (d + 1)} {j : Fin d} (hk : k = j.succ) :
    HEq (Fin.cons (α := β) x f k) (f j) := by
  subst hk; rw [Fin.cons_succ]

private theorem evalPrefix_add_succ_eqv {M : Type w} {d m : ℕ}
    (q : Fin (d + 1 + m) → SOQuantifier) (ar : Fin (d + 1 + m) → ℕ)
    (P : RelInterp ar M → Prop)
    (ih : ∀ (q' : Fin (d + m) → SOQuantifier) (ar' : Fin (d + m) → ℕ) (P' : RelInterp ar' M → Prop),
      evalPrefix q' ar' P' ↔
        evalPrefix (fun i : Fin d => q' (Fin.castAdd m i))
          (fun i : Fin d => ar' (Fin.castAdd m i)) fun U =>
        evalPrefix (fun j : Fin m => q' (Fin.natAdd d j))
          (fun j : Fin m => ar' (Fin.natAdd d j)) fun R =>
          P' (fun i =>
            if h : i.val < d then
              cast (congrArg (fun n => Set (Fin n → M))
                (congrArg ar' (Fin.ext (by simp [Fin.castAdd])))) (U ⟨i.val, h⟩)
            else
              cast (congrArg (fun n => Set (Fin n → M))
                (congrArg ar' (Fin.ext (by simp [Fin.natAdd]; omega))))
                (R ⟨i.val - d, by omega⟩)))
    (hN : d + m + 1 = d + 1 + m)
    (R₀ : Set (Fin ((ar ∘ finCongr hN) 0) → M))
    (hcast0 : ar (Fin.castAdd m (0 : Fin (d + 1))) = (ar ∘ finCongr hN) 0) :
    evalPrefix (fun i => (q ∘ finCongr hN) i.succ) (fun i => (ar ∘ finCongr hN) i.succ)
      (fun Rs => P (fun i => cast (congrArg (fun n => Set (Fin n → M))
        (congrArg ar (Equiv.apply_symm_apply (finCongr hN) i)))
        (Fin.cons (α := fun k : Fin (d + m + 1) => Set (Fin ((ar ∘ finCongr hN) k) → M))
          R₀ Rs ((finCongr hN).symm i)))) ↔
    evalPrefix (fun i : Fin d => q (Fin.castAdd m i.succ))
      (fun i : Fin d => ar (Fin.castAdd m i.succ)) fun U =>
    evalPrefix (fun j : Fin m => q (Fin.natAdd (d + 1) j))
      (fun j : Fin m => ar (Fin.natAdd (d + 1) j)) fun R =>
      P (fun i =>
        if h : i.val < d + 1 then
          cast (congrArg (fun n => Set (Fin n → M))
            (congrArg ar (Fin.ext rfl)))
            (Fin.cons (α := fun k : Fin (d + 1) => Set (Fin (ar (Fin.castAdd m k)) → M))
              (cast (congrArg (fun n => Set (Fin n → M)) hcast0.symm) R₀) U ⟨i.val, h⟩)
        else
          cast (congrArg (fun n => Set (Fin n → M))
            (congrArg ar (Fin.ext (by simp [Fin.natAdd]; omega))))
            (R ⟨i.val - (d + 1), by omega⟩)) := by
  refine (ih (fun i => (q ∘ finCongr hN) i.succ) (fun i => (ar ∘ finCongr hN) i.succ) _).trans ?_
  have hq' : (fun i : Fin d => (q ∘ finCongr hN) (Fin.castAdd m i).succ) =
      fun i : Fin d => q (Fin.castAdd m i.succ) :=
    funext fun i => congrArg q (Fin.ext (by simp))
  have har' : (fun i : Fin d => (ar ∘ finCongr hN) (Fin.castAdd m i).succ) =
      fun i : Fin d => ar (Fin.castAdd m i.succ) :=
    funext fun i => congrArg ar (Fin.ext (by simp))
  have hq'' : (fun j : Fin m => (q ∘ finCongr hN) (Fin.natAdd d j).succ) =
      fun j : Fin m => q (Fin.natAdd (d + 1) j) :=
    funext fun j => congrArg q (Fin.ext (by simp; omega))
  have har'' : (fun j : Fin m => (ar ∘ finCongr hN) (Fin.natAdd d j).succ) =
      fun j : Fin m => ar (Fin.natAdd (d + 1) j) :=
    funext fun j => congrArg ar (Fin.ext (by simp; omega))
  refine evalPrefix_heq_congr hq' har' fun U₁ U₂ hU => ?_
  refine evalPrefix_heq_congr hq'' har'' fun R₁ R₂ hR => iff_of_eq (congrArg P (funext fun i => ?_))
  apply eq_of_heq
  apply cast_heq_left
  by_cases hi0 : i.val = 0
  · have his : (finCongr hN).symm i = 0 := Fin.ext hi0
    have hlt0 : i.val < d + 1 := by omega
    have hidx0 : (⟨i.val, hlt0⟩ : Fin (d + 1)) = 0 := Fin.ext hi0
    rw [his, Fin.cons_zero]
    simp only [hlt0, ↓reduceDIte]
    apply cast_heq_right
    exact (HEq.trans
      (fin_cons_heq_zero (β := fun k : Fin (d + 1) => Set (Fin (ar (Fin.castAdd m k)) → M))
        _ U₂ hidx0)
      (cast_heq_left HEq.rfl)).symm
  · have his : (finCongr hN).symm i = Fin.succ ⟨i.val - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [his, Fin.cons_succ]
    by_cases hlt : i.val < d + 1
    · have hlt' : i.val - 1 < d := by omega
      have hidx : (⟨i.val, hlt⟩ : Fin (d + 1)) = Fin.succ ⟨i.val - 1, hlt'⟩ :=
        Fin.ext (by simp; omega)
      simp only [hlt', hlt, ↓reduceDIte]
      apply cast_heq_left
      apply cast_heq_right
      exact (hU ⟨i.val - 1, hlt'⟩).trans
        (fin_cons_heq_succ (β := fun k : Fin (d + 1) => Set (Fin (ar (Fin.castAdd m k)) → M))
          _ U₂ hidx).symm
    · have hlt' : ¬ i.val - 1 < d := by omega
      simp only [hlt', hlt, ↓reduceDIte]
      apply cast_heq_left
      apply cast_heq_right
      have hEqIdx : (⟨i.val - 1 - d, by omega⟩ : Fin m) = ⟨i.val - (d + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      exact (hR ⟨i.val - 1 - d, by omega⟩).trans (relInterp_heq R₂ hEqIdx)

/-- Evaluate `evalPrefix` split at index `d`: outer `Fin d` quantifiers, then inner `Fin m`. -/
theorem evalPrefix_add {M : Type w} (d m : ℕ)
    (q : Fin (d + m) → SOQuantifier) (ar : Fin (d + m) → ℕ)
    (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔
      evalPrefix (fun i : Fin d => q (Fin.castAdd m i))
        (fun i : Fin d => ar (Fin.castAdd m i)) fun U =>
      evalPrefix (fun j : Fin m => q (Fin.natAdd d j))
        (fun j : Fin m => ar (Fin.natAdd d j)) fun R =>
        P (fun i =>
          if h : i.val < d then
            cast (congrArg (fun n => Set (Fin n → M))
              (congrArg ar (Fin.ext (by simp [Fin.castAdd])))) (U ⟨i.val, h⟩)
          else
            cast (congrArg (fun n => Set (Fin n → M))
              (congrArg ar (Fin.ext (by simp [Fin.natAdd]; omega))))
              (R ⟨i.val - d, by omega⟩)) := by
  induction d with
  | zero =>
    rw [evalPrefix_zero]
    have h0 : m = 0 + m := (Nat.zero_add m).symm
    rw [evalPrefix_finCongr h0]
    have hq : q ∘ finCongr h0 = fun j : Fin m => q (Fin.natAdd 0 j) :=
      funext fun j => congrArg q (Fin.ext (by simp [Fin.natAdd]))
    have har : ar ∘ finCongr h0 = fun j : Fin m => ar (Fin.natAdd 0 j) :=
      funext fun j => congrArg ar (Fin.ext (by simp [Fin.natAdd]))
    refine evalPrefix_heq_congr hq har fun R₁ R₂ hR => iff_of_eq (congrArg P (funext fun i => ?_))
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    apply eq_of_heq
    apply cast_heq_left
    apply cast_heq_right
    have hi : (finCongr h0).symm i = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [hi]
    exact hR ⟨i.val, by omega⟩
  | succ d ih =>
    have hN : d + m + 1 = d + 1 + m := Nat.add_right_comm d m 1
    rw [evalPrefix_finCongr hN q ar P, evalPrefix_succ, evalPrefix_succ]
    have hq0 : (q ∘ finCongr hN) 0 = q (Fin.castAdd m (0 : Fin (d + 1))) :=
      congrArg q (Fin.ext rfl)
    rw [hq0]
    have hcast0 : ar (Fin.castAdd m (0 : Fin (d + 1))) = (ar ∘ finCongr hN) 0 :=
      congrArg ar (Fin.ext rfl)
    cases h : q (Fin.castAdd m (0 : Fin (d + 1))) <;> dsimp only
    · constructor
      · rintro ⟨R₀, hR₀⟩
        exact ⟨cast (congrArg (fun n => Set (Fin n → M)) hcast0.symm) R₀,
          (evalPrefix_add_succ_eqv q ar P ih hN R₀ hcast0).1 hR₀⟩
      · rintro ⟨R₀, hR₀⟩
        refine ⟨cast (congrArg (fun n => Set (Fin n → M)) hcast0) R₀,
          (evalPrefix_add_succ_eqv q ar P ih hN _ hcast0).2 ?_⟩
        simpa using hR₀
    · constructor
      · intro hAll R₀
        have hstep := hAll (cast (congrArg (fun n => Set (Fin n → M)) hcast0) R₀)
        simpa using (evalPrefix_add_succ_eqv q ar P ih hN _ hcast0).1 hstep
      · intro hAll R₀
        exact (evalPrefix_add_succ_eqv q ar P ih hN R₀ hcast0).2
          (hAll (cast (congrArg (fun n => Set (Fin n → M)) hcast0.symm) R₀))

/-- Evaluate `evalPrefix` split at index `d`: outer `Fin d`, pivot `d`, inner `Fin m`. -/
theorem evalPrefix_split {M : Type w} {d m : ℕ}
    (q : Fin (d + 1 + m) → SOQuantifier) (ar : Fin (d + 1 + m) → ℕ)
    (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔
      evalPrefix (fun i : Fin d =>
          q (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i)))
        (fun i : Fin d =>
          ar (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.castAdd (1 + m) i))) fun U =>
      evalPrefix (fun i : Fin (1 + m) =>
          q (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.natAdd d i)))
        (fun i : Fin (1 + m) =>
          ar (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.natAdd d i)))
        fun (PR : RelInterp (fun i : Fin (1 + m) =>
            ar (Fin.cast (Nat.add_assoc d 1 m).symm (Fin.natAdd d i))) M) =>
          P (fun i =>
            if h : i.val < d then
              cast (congrArg (fun n => Set (Fin n → M))
                (congrArg ar (Fin.ext (by simp [Fin.castAdd])))) (U ⟨i.val, h⟩)
            else
              cast (congrArg (fun n => Set (Fin n → M))
                (congrArg ar (Fin.ext (by simp [Fin.natAdd]; omega))))
                (PR ⟨i.val - d, by omega⟩)) := by
  have hassoc : d + (1 + m) = d + 1 + m := (Nat.add_assoc d 1 m).symm
  rw [evalPrefix_finCongr hassoc, evalPrefix_add d (1 + m)]
  refine evalPrefix_congr fun U => evalPrefix_congr fun PR => iff_of_eq (congrArg P ?_)
  funext i
  by_cases h : i.val < d
  · have hi : (finCongr hassoc).symm i = Fin.castAdd (1 + m) ⟨i.val, h⟩ := Fin.ext rfl
    have hlt : (Fin.castAdd (1 + m) ⟨i.val, h⟩ : Fin (d + (1 + m))).val < d := h
    simp only [h, hlt, hi, ↓reduceDIte]
    apply eq_of_heq
    apply cast_heq_left
    apply cast_heq_left
    apply cast_heq_right
    exact relInterp_heq U (Fin.ext (by simp))
  · have hi : (finCongr hassoc).symm i = Fin.natAdd d ⟨i.val - d, by omega⟩ :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    have hlt : ¬ (Fin.natAdd d ⟨i.val - d, by omega⟩ : Fin (d + (1 + m))).val < d := by
      simp [Fin.natAdd]
    simp only [h, hlt, hi, ↓reduceDIte]
    apply eq_of_heq
    apply cast_heq_left
    apply cast_heq_left
    apply cast_heq_right
    exact relInterp_heq PR (Fin.ext (by simp))

/-- Evaluate `evalPrefix` split into outer `Fin k` and trailing existential `Fin r`. -/
theorem evalPrefix_split_ex {M : Type w} (k r : ℕ)
    (q : Fin (k + r) → SOQuantifier) (ar : Fin (k + r) → ℕ)
    (hr : ∀ j : Fin r, q (Fin.natAdd k j) = .ex) (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔
      evalPrefix (fun i : Fin k => q (Fin.castAdd r i))
        (fun i : Fin k => ar (Fin.castAdd r i)) fun U =>
        ∃ R : RelInterp (fun j : Fin r => ar (Fin.natAdd k j)) M,
          P (fun i =>
            if h : i.val < k then
              cast (congrArg (fun n => Set (Fin n → M))
                (congrArg ar (Fin.ext (by simp [Fin.castAdd])))) (U ⟨i.val, h⟩)
            else
              cast (congrArg (fun n => Set (Fin n → M))
                (congrArg ar (Fin.ext (by simp [Fin.natAdd]; omega))))
                (R ⟨i.val - k, by omega⟩)) := by
  rw [evalPrefix_add k r]
  refine evalPrefix_congr fun U => ?_
  exact evalPrefix_ex_iff (q := fun j : Fin r => q (Fin.natAdd k j))
    (ar := fun j : Fin r => ar (Fin.natAdd k j)) hr _

end EliminateUniversalHelpers

end Papers.arxiv_2209_04837
