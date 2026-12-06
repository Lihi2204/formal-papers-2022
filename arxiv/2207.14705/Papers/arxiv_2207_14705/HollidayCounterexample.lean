module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Tong, Dag Westerståhl, "Carnap's
   problem for intuitionistic propositional logic", arXiv:2207.14705,
   https://arxiv.org/abs/2207.14705. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Glivenko
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sets.Opens

import Mathlib.Data.Fin.Basic
import Mathlib.Topology.Order.Basic

/-!
# Holliday Counterexample for Theorem-Validity vs Consistency

Formalization of Holliday's topological counterexample from Section 2.3 of Tong and Westerståhl,
showing that theorem-validity for intuitionistic propositional logic (`IPC`) does not suffice for
Carnap categoricity in topological semantics: over any topological space `X`, Holliday's
regular-open interpretation validates all classical (hence all intuitionistic) theorems while
failing to be consistent with intuitionistic consequence whenever `X` admits a dense proper open
subset, and differing from the standard topological interpretation whenever `X` admits a
non-regular open set.

## Main declarations

- `NegIntFormula`, `NegIntFormula.toIntFormula`, `NegIntFormula.ClassicValid`,
  `NegIntFormula.classicValid_iff_classicIntProvable`: propositional formulas in the primitive
  signature `{¬, ∧, ∨, →}`, embedding into `IntFormula`, and classical Boolean validity vs
  provability.
- `NegTopoInterpretation`, `NegTopoInterpretation.eval`, `NegTopoInterpretation.ConsistentWith`,
  `standardNegTopoInterpretation`, `coe_eval_standardNegTopo_eq`,
  `coe_eval_standardNegTopo_neg_neg`, `coe_eval_standardNegTopo_neg_neg_neg`: topological
  interpretations in `{¬, ∧, ∨, →}`, consistency with a consequence relation, and double/triple
  negation interior-closure identities.
- `regOpen`, `hollidayTopoInterpretation`, `NegIntFormula.hollidayTrans`,
  `classicValid_iff_intProvable_hollidayTrans`,
  `eval_hollidayTopo_eq_eval_standard_hollidayTrans`, `eval_hollidayTopo_eq_top_of_intProvable`,
  `eval_hollidayTopo_eq_top_of_classicValid`: Holliday's topological interpretation, negative
  translation `g`, classical adequacy of `g`, and theorem-validity of Holliday's interpretation.
- `hollidayTopoInterpretation_ne_standard_of_exists_nonregular`,
  `hollidayTopoInterpretation_real_ne_standard`, `alexandroffFin2`,
  `hollidayKripkeInterpretation_fin2_ne_standard`,
  `not_consistentWith_hollidayTopo_of_exists_dense_ne_top`, `not_consistentWith_hollidayTopo_real`:
  separation from the standard interpretation on `ℝ` and Alexandroff `Fin 2`, and failure of
  consistency with `IntProvable`.
- `literalWes3cImp`, `literalWes3cInterpretation`, `erratum_wes3c_counterexample`,
  `erratum_ex28b_discrete_counterexample`, `erratum_ex28b_indiscrete_counterexample`: formal
  counterexamples documenting the source discrepancies in the literal implication clause and
  unqualified
  non-standardness claim.

## Source correspondence

- `Carnap_s_problem_for_IL.tex` (Example 2.8, topological truth definition, and equations
  Wes1–Wes6): all definitions, identities, validity and non-consistency results, and concrete
  topological counterexamples.

## Formalization Notes

- In Wes3(c) (line 495), `I^{\Omega(X)}(\to)(U, V)` is written with `I^{\Omega(X)}(\neg)`
  applied to `U` instead of `V`; `hollidayTopoInterpretation` uses the intended `V`, while
  `erratum_wes3c_counterexample` refutes theorem-validity for the literal formula.
- In Wes4(c) (line 506), `g(\neg\varphi)` is written as `\neg\neg\neg g(\psi)` instead of
  `\neg\neg\neg g(\varphi)`.
- In Example 2.8(b) (line 473), `I^{\Omega(X)} \neq I^{\Omega(X)}_{\mathrm{st}}`
  is stated for every topological space `X`, which fails on spaces in which every open set is
  closed (clopen), equivalently spaces whose open-set Heyting algebra `\Omega(X)` is Boolean
  (locally indiscrete / partition topologies, such as discrete or indiscrete `Fin 2`:
  `erratum_ex28b_discrete_counterexample`, `erratum_ex28b_indiscrete_counterexample`);
  `hollidayTopoInterpretation_ne_standard_of_exists_nonregular` formalizes the sharp condition
  that `X` has a non-regular open set.
-/

public section

universe u

namespace Papers.arxiv_2207_14705

/-! ### Propositional Language in Primitive Signature `{¬, ∧, ∨, →}` -/

/-- Intuitionistic propositional formulas over `P : Type u` in the primitive signature
`{¬, ∧, ∨, →}` without a primitive falsum constant `⊥`. -/
inductive NegIntFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : NegIntFormula P
  /-- Syntactic negation `¬ φ`. -/
  | neg (φ : NegIntFormula P) : NegIntFormula P
  /-- Syntactic conjunction `φ ∧ ψ`. -/
  | and (φ ψ : NegIntFormula P) : NegIntFormula P
  /-- Syntactic disjunction `φ ∨ ψ`. -/
  | or (φ ψ : NegIntFormula P) : NegIntFormula P
  /-- Syntactic implication `φ → ψ`. -/
  | imp (φ ψ : NegIntFormula P) : NegIntFormula P
  deriving DecidableEq

namespace NegIntFormula

section Syntax
variable {P : Type u}

/-- Embedding of `NegIntFormula P` into `IntFormula P`, translating `¬ φ` to `IntFormula.neg`. -/
@[expose] def toIntFormula : NegIntFormula P → IntFormula P
  | var p => .var p
  | neg φ => φ.toIntFormula.neg
  | and φ ψ => φ.toIntFormula.and ψ.toIntFormula
  | or φ ψ => φ.toIntFormula.or ψ.toIntFormula
  | imp φ ψ => φ.toIntFormula.imp ψ.toIntFormula

/-- Embedding an atomic variable `NegIntFormula.var p` yields `IntFormula.var p`. -/
@[simp, grind =] lemma toIntFormula_var (p : P) :
    (var p).toIntFormula = IntFormula.var p := rfl

/-- Embedding commutes with syntactic negation `neg`. -/
@[simp, grind =] lemma toIntFormula_neg (φ : NegIntFormula P) :
    φ.neg.toIntFormula = φ.toIntFormula.neg := rfl

/-- Embedding commutes with syntactic conjunction `and`. -/
@[simp, grind =] lemma toIntFormula_and (φ ψ : NegIntFormula P) :
    (φ.and ψ).toIntFormula = φ.toIntFormula.and ψ.toIntFormula := rfl

/-- Embedding commutes with syntactic disjunction `or`. -/
@[simp, grind =] lemma toIntFormula_or (φ ψ : NegIntFormula P) :
    (φ.or ψ).toIntFormula = φ.toIntFormula.or ψ.toIntFormula := rfl

/-- Embedding commutes with syntactic implication `imp`. -/
@[simp, grind =] lemma toIntFormula_imp (φ ψ : NegIntFormula P) :
    (φ.imp ψ).toIntFormula = φ.toIntFormula.imp ψ.toIntFormula := rfl

/-- Classical semantic validity of `φ : NegIntFormula P`: `φ.toIntFormula` evaluates to `⊤` under
every valuation into every Boolean algebra `B : Type`. -/
@[expose] def ClassicValid (φ : NegIntFormula P) : Prop :=
  ∀ (B : Type) [BooleanAlgebra B] (v : P → B), φ.toIntFormula.eval v = ⊤

/-- Definitional unfolding of `NegIntFormula.ClassicValid`. -/
lemma classicValid_def (φ : NegIntFormula P) :
    φ.ClassicValid = ∀ (B : Type) [BooleanAlgebra B] (v : P → B), φ.toIntFormula.eval v = ⊤ :=
  rfl

private lemma bind_eq_self_of_forall_varSet {Q : Type*} {χ : IntFormula Q}
    {σ : Q → IntFormula Q} (h : ∀ q ∈ χ.varSet, σ q = .var q) : χ.bind σ = χ := by
  induction χ with
  | var q => exact h q (Set.mem_singleton q)
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ fun q hq ↦ h q (Set.mem_union_left _ hq),
      ih₂ fun q hq ↦ h q (Set.mem_union_right _ hq)]

/-- Classical semantic validity across `Type`-valued Boolean algebras coincides with classical
provability `ClassicIntProvable ∅ φ.toIntFormula`. -/
theorem classicValid_iff_classicIntProvable (φ : NegIntFormula P) :
    φ.ClassicValid ↔ ClassicIntProvable ∅ φ.toIntFormula := by
  classical
  refine ⟨fun h ↦ ?_, fun h B _ v ↦ h.eval_eq_top (IntFormula.modelsTheory_empty v)⟩
  let ψ := φ.toIntFormula
  let Q := Option (Fin ψ.varList.length)
  let f : P → Q := fun p ↦
    if hp : p ∈ ψ.varList then some ⟨ψ.varList.idxOf p, List.idxOf_lt_length_iff.mpr hp⟩
    else none
  let g : Q → IntFormula P
    | some i => .var (ψ.varList.get i)
    | none => .bot
  have hprovQ : ClassicIntProvable (∅ : Set (IntFormula Q)) (ψ.map f) := by
    rw [ClassicIntProvable.iff_forall_eval_eq_top]
    intro B _ w _
    rw [IntFormula.eval_map]
    exact h B (w ∘ f)
  have hbind : (ψ.map f).bind g = ψ := by
    rw [IntFormula.map_eq_bind, IntFormula.bind_bind]
    refine bind_eq_self_of_forall_varSet fun p hp ↦ ?_
    have hpL : p ∈ ψ.varList := IntFormula.mem_varList_iff.mpr hp
    simp [f, g, hpL]
  simpa [ψ, hbind] using ClassicIntProvable.bind g hprovQ

end Syntax
end NegIntFormula

/-! ### Topological Interpretations in Signature `{¬, ∧, ∨, →}` -/

/-- A topological interpretation of propositional formulas in the signature `{¬, ∧, ∨, →}` over
a topological space `X`, assigning operations on `TopologicalSpace.Opens X` to each connective. -/
@[ext]
structure NegTopoInterpretation (X : Type*) [TopologicalSpace X] where
  /-- Interpretation of unary negation `¬`. -/
  neg : TopologicalSpace.Opens X → TopologicalSpace.Opens X
  /-- Interpretation of binary conjunction `∧`. -/
  and : TopologicalSpace.Opens X → TopologicalSpace.Opens X → TopologicalSpace.Opens X
  /-- Interpretation of binary disjunction `∨`. -/
  or : TopologicalSpace.Opens X → TopologicalSpace.Opens X → TopologicalSpace.Opens X
  /-- Interpretation of binary implication `→`. -/
  imp : TopologicalSpace.Opens X → TopologicalSpace.Opens X → TopologicalSpace.Opens X

namespace NegTopoInterpretation

/-- Compositional evaluation of `φ : NegIntFormula P` under a topological valuation
`v : P → TopologicalSpace.Opens X` relative to `I : NegTopoInterpretation X`. -/
@[expose] def eval {X : Type*} [TopologicalSpace X] {P : Type u} (I : NegTopoInterpretation X)
    (v : P → TopologicalSpace.Opens X) : NegIntFormula P → TopologicalSpace.Opens X
  | .var p => v p
  | .neg φ => I.neg (I.eval v φ)
  | .and φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .or φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .imp φ ψ => I.imp (I.eval v φ) (I.eval v ψ)

/-- Topological evaluation of an atomic variable `NegIntFormula.var p` returns `v p`. -/
@[simp, grind =] lemma eval_var {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (v : P → TopologicalSpace.Opens X) (p : P) :
    I.eval v (.var p) = v p := rfl

/-- Topological evaluation of `φ.neg` applies `I.neg` to `I.eval v φ`. -/
@[simp, grind =] lemma eval_neg {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (v : P → TopologicalSpace.Opens X) (φ : NegIntFormula P) :
    I.eval v φ.neg = I.neg (I.eval v φ) := rfl

/-- Topological evaluation of `φ.and ψ` applies `I.and` to `I.eval v φ` and `I.eval v ψ`. -/
@[simp, grind =] lemma eval_and {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (v : P → TopologicalSpace.Opens X)
    (φ ψ : NegIntFormula P) :
    I.eval v (φ.and ψ) = I.and (I.eval v φ) (I.eval v ψ) := rfl

/-- Topological evaluation of `φ.or ψ` applies `I.or` to `I.eval v φ` and `I.eval v ψ`. -/
@[simp, grind =] lemma eval_or {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (v : P → TopologicalSpace.Opens X)
    (φ ψ : NegIntFormula P) :
    I.eval v (φ.or ψ) = I.or (I.eval v φ) (I.eval v ψ) := rfl

/-- Topological evaluation of `φ.imp ψ` applies `I.imp` to `I.eval v φ` and `I.eval v ψ`. -/
@[simp, grind =] lemma eval_imp {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (v : P → TopologicalSpace.Opens X)
    (φ ψ : NegIntFormula P) :
    I.eval v (φ.imp ψ) = I.imp (I.eval v φ) (I.eval v ψ) := rfl

/-- Consistency of `I : NegTopoInterpretation X` with a consequence relation `entails`: whenever
`Γ` entails `φ` (after embedding into `IntFormula P`), every topological valuation `v` satisfies
`⋂ ψ ∈ Γ, (I.eval v ψ : Set X) ⊆ (I.eval v φ : Set X)`. -/
@[expose] def ConsistentWith {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Set (NegIntFormula P)) (φ : NegIntFormula P),
    entails (NegIntFormula.toIntFormula '' Γ) φ.toIntFormula →
      ∀ v : P → TopologicalSpace.Opens X,
        (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X)

/-- Definitional unfolding of `NegTopoInterpretation.ConsistentWith`. -/
lemma consistentWith_def {X : Type*} [TopologicalSpace X] {P : Type u}
    (I : NegTopoInterpretation X) (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails =
      ∀ (Γ : Set (NegIntFormula P)) (φ : NegIntFormula P),
        entails (NegIntFormula.toIntFormula '' Γ) φ.toIntFormula →
          ∀ v : P → TopologicalSpace.Opens X,
            (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X) :=
  rfl

end NegTopoInterpretation

/-- The standard topological interpretation on `TopologicalSpace.Opens X`, interpreting `¬`, `∧`,
`∨`, `→` by Heyting pseudocomplement `Uᶜ`, meet `⊓`, join `⊔`, and Heyting implication `⇨`. -/
@[expose] def standardNegTopoInterpretation (X : Type*) [TopologicalSpace X] :
    NegTopoInterpretation X where
  neg U := Uᶜ
  and U V := U ⊓ V
  or U V := U ⊔ V
  imp U V := U ⇨ V

/-- Negation under `standardNegTopoInterpretation X` is Heyting pseudocomplement `Uᶜ`. -/
@[simp, grind =] lemma standardNegTopoInterpretation_neg {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) : (standardNegTopoInterpretation X).neg U = Uᶜ := rfl

/-- Conjunction under `standardNegTopoInterpretation X` is binary meet `U ⊓ V`. -/
@[simp, grind =] lemma standardNegTopoInterpretation_and {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (standardNegTopoInterpretation X).and U V = U ⊓ V := rfl

/-- Disjunction under `standardNegTopoInterpretation X` is binary join `U ⊔ V`. -/
@[simp, grind =] lemma standardNegTopoInterpretation_or {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (standardNegTopoInterpretation X).or U V = U ⊔ V := rfl

/-- Implication under `standardNegTopoInterpretation X` is Heyting implication `U ⇨ V`. -/
@[simp, grind =] lemma standardNegTopoInterpretation_imp {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (standardNegTopoInterpretation X).imp U V = U ⇨ V := rfl

/-- Evaluation under `standardNegTopoInterpretation X` agrees with Heyting evaluation of
`φ.toIntFormula` in `TopologicalSpace.Opens X`. -/
@[simp, grind =] theorem coe_eval_standardNegTopo_eq {X : Type*} [TopologicalSpace X]
    {P : Type u} (v : P → TopologicalSpace.Opens X) (φ : NegIntFormula P) :
    (standardNegTopoInterpretation X).eval v φ = φ.toIntFormula.eval v := by
  induction φ <;> simp [*]

private lemma coe_compl_compl_opens {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    ((Uᶜᶜ : TopologicalSpace.Opens X) : Set X) = interior (closure (U : Set X)) := by
  rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl,
    TopologicalSpace.Opens.coe_compl_eq_interior_compl]
  nth_rw 2 [interior_compl]
  rw [compl_compl]

/-- Carrier set identity for double negation under `standardNegTopoInterpretation X`:
`⟦¬¬φ⟧_v = interior (closure ⟦φ⟧_v)`. -/
theorem coe_eval_standardNegTopo_neg_neg {X : Type*} [TopologicalSpace X] {P : Type u}
    (v : P → TopologicalSpace.Opens X) (φ : NegIntFormula P) :
    (((standardNegTopoInterpretation X).eval v φ.neg.neg : TopologicalSpace.Opens X) : Set X) =
      interior (closure (((standardNegTopoInterpretation X).eval v φ :
        TopologicalSpace.Opens X) : Set X)) := by
  simp only [NegTopoInterpretation.eval_neg, standardNegTopoInterpretation_neg]
  exact coe_compl_compl_opens _

/-- Carrier set identity for triple negation under `standardNegTopoInterpretation X`:
`⟦¬¬¬φ⟧_v = interior (interior (closure ⟦φ⟧_v))ᶜ`. -/
theorem coe_eval_standardNegTopo_neg_neg_neg {X : Type*} [TopologicalSpace X] {P : Type u}
    (v : P → TopologicalSpace.Opens X) (φ : NegIntFormula P) :
    (((standardNegTopoInterpretation X).eval v φ.neg.neg.neg :
        TopologicalSpace.Opens X) : Set X) =
      interior (interior (closure (((standardNegTopoInterpretation X).eval v φ :
        TopologicalSpace.Opens X) : Set X)))ᶜ := by
  simp only [NegTopoInterpretation.eval_neg, standardNegTopoInterpretation_neg]
  rw [TopologicalSpace.Opens.coe_compl_eq_interior_compl, coe_compl_compl_opens]

/-! ### Holliday's Regular-Open Interpretation and Negative Translation -/

/-- Double-negation regularization `Uᶜᶜ` on `TopologicalSpace.Opens X`, whose underlying set is
`interior (closure (U : Set X))`. -/
@[expose] def regOpen {X : Type*} [TopologicalSpace X] (U : TopologicalSpace.Opens X) :
    TopologicalSpace.Opens X :=
  Uᶜᶜ

/-- Definitional unfolding of `regOpen`. -/
@[grind =] lemma regOpen_def {X : Type*} [TopologicalSpace X] (U : TopologicalSpace.Opens X) :
    regOpen U = Uᶜᶜ := rfl

/-- Underlying set of `regOpen U` is `interior (closure (U : Set X))`. -/
@[simp, norm_cast, grind =] lemma coe_regOpen {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    ((regOpen U : TopologicalSpace.Opens X) : Set X) = interior (closure (U : Set X)) :=
  coe_compl_compl_opens U

/-- Holliday's topological interpretation on `TopologicalSpace.Opens X`, regularizing conjunctions
and negations via `regOpen` and interpreting `→` and `∨` classically from `∧` and `¬`. -/
@[expose] def hollidayTopoInterpretation (X : Type*) [TopologicalSpace X] :
    NegTopoInterpretation X where
  neg U := (regOpen U)ᶜ
  and U V := regOpen U ⊓ regOpen V
  imp U V := (regOpen (regOpen U ⊓ regOpen (regOpen V)ᶜ))ᶜ
  or U V := (regOpen (regOpen (regOpen U)ᶜ ⊓ regOpen (regOpen V)ᶜ))ᶜ

/-- Negation under `hollidayTopoInterpretation X` is `(regOpen U)ᶜ`. -/
@[grind =] lemma hollidayTopoInterpretation_neg {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    (hollidayTopoInterpretation X).neg U = (regOpen U)ᶜ := rfl

/-- Conjunction under `hollidayTopoInterpretation X` is `regOpen U ⊓ regOpen V`. -/
@[grind =] lemma hollidayTopoInterpretation_and {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (hollidayTopoInterpretation X).and U V = regOpen U ⊓ regOpen V := rfl

/-- Implication under `hollidayTopoInterpretation X` satisfies
`I.imp U V = I.neg (I.and U (I.neg V))`. -/
@[grind =] lemma hollidayTopoInterpretation_imp {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (hollidayTopoInterpretation X).imp U V =
      (hollidayTopoInterpretation X).neg
        ((hollidayTopoInterpretation X).and U ((hollidayTopoInterpretation X).neg V)) := rfl

/-- Disjunction under `hollidayTopoInterpretation X` satisfies
`I.or U V = I.neg (I.and (I.neg U) (I.neg V))`. -/
@[grind =] lemma hollidayTopoInterpretation_or {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (hollidayTopoInterpretation X).or U V =
      (hollidayTopoInterpretation X).neg
        ((hollidayTopoInterpretation X).and
          ((hollidayTopoInterpretation X).neg U)
          ((hollidayTopoInterpretation X).neg V)) := rfl

private lemma regOpen_inf_regOpen {X : Type*} [TopologicalSpace X]
    (A B : TopologicalSpace.Opens X) :
    regOpen (regOpen A ⊓ regOpen B) = regOpen A ⊓ regOpen B := by
  simp only [regOpen_def, compl_compl_inf_distrib, compl_compl_compl]

private lemma regOpen_neg {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    regOpen ((hollidayTopoInterpretation X).neg U) = (hollidayTopoInterpretation X).neg U :=
  compl_compl_compl _

/-- Carrier set of `(hollidayTopoInterpretation X).neg U` is
`interior (interior (closure (U : Set X)))ᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_hollidayTopoInterpretation_neg {X : Type*}
    [TopologicalSpace X] (U : TopologicalSpace.Opens X) :
    (((hollidayTopoInterpretation X).neg U : TopologicalSpace.Opens X) : Set X) =
      interior (interior (closure (U : Set X)))ᶜ := by
  rw [hollidayTopoInterpretation_neg, TopologicalSpace.Opens.coe_compl_eq_interior_compl,
    coe_regOpen]

/-- Carrier set of `(hollidayTopoInterpretation X).and U V` is
`interior (closure (U : Set X)) ∩ interior (closure (V : Set X))`. -/
@[simp, norm_cast, grind =] theorem coe_hollidayTopoInterpretation_and {X : Type*}
    [TopologicalSpace X] (U V : TopologicalSpace.Opens X) :
    (((hollidayTopoInterpretation X).and U V : TopologicalSpace.Opens X) : Set X) =
      interior (closure (U : Set X)) ∩ interior (closure (V : Set X)) := by
  rw [hollidayTopoInterpretation_and, TopologicalSpace.Opens.coe_inf, coe_regOpen, coe_regOpen]

/-- Carrier set of `(hollidayTopoInterpretation X).imp U V` is
`interior (interior (closure (U : Set X)) ∩ interior (interior (closure (V : Set X)))ᶜ)ᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_hollidayTopoInterpretation_imp {X : Type*}
    [TopologicalSpace X] (U V : TopologicalSpace.Opens X) :
    (((hollidayTopoInterpretation X).imp U V : TopologicalSpace.Opens X) : Set X) =
      interior (interior (closure (U : Set X)) ∩
        interior (interior (closure (V : Set X)))ᶜ)ᶜ := by
  rw [hollidayTopoInterpretation_imp, hollidayTopoInterpretation_neg,
    hollidayTopoInterpretation_and, regOpen_inf_regOpen, regOpen_neg,
    TopologicalSpace.Opens.coe_compl_eq_interior_compl, TopologicalSpace.Opens.coe_inf,
    coe_regOpen, coe_hollidayTopoInterpretation_neg]

/-- Carrier set of `(hollidayTopoInterpretation X).or U V` is
`interior (interior (interior (closure U))ᶜ ∩ interior (interior (closure V))ᶜ)ᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_hollidayTopoInterpretation_or {X : Type*}
    [TopologicalSpace X] (U V : TopologicalSpace.Opens X) :
    (((hollidayTopoInterpretation X).or U V : TopologicalSpace.Opens X) : Set X) =
      interior (interior (interior (closure (U : Set X)))ᶜ ∩
        interior (interior (closure (V : Set X)))ᶜ)ᶜ := by
  rw [hollidayTopoInterpretation_or, hollidayTopoInterpretation_neg,
    hollidayTopoInterpretation_and, regOpen_inf_regOpen, regOpen_neg, regOpen_neg,
    TopologicalSpace.Opens.coe_compl_eq_interior_compl, TopologicalSpace.Opens.coe_inf,
    coe_hollidayTopoInterpretation_neg, coe_hollidayTopoInterpretation_neg]

/-- Holliday's negative translation `g : NegIntFormula P → NegIntFormula P`, fixing atomic variables
and inserting double/triple negations corresponding to `hollidayTopoInterpretation`. -/
@[expose] def NegIntFormula.hollidayTrans {P : Type u} : NegIntFormula P → NegIntFormula P
  | .var p => .var p
  | .and φ ψ => φ.hollidayTrans.neg.neg.and ψ.hollidayTrans.neg.neg
  | .neg φ => φ.hollidayTrans.neg.neg.neg
  | .imp φ ψ => (φ.hollidayTrans.and ψ.hollidayTrans.neg).neg
  | .or φ ψ => (φ.hollidayTrans.neg.and ψ.hollidayTrans.neg).neg

/-- Holliday's negative translation fixes atomic variables `var p`. -/
@[simp, grind =] lemma NegIntFormula.hollidayTrans_var {P : Type u} (p : P) :
    (NegIntFormula.var p).hollidayTrans = .var p := rfl

/-- Holliday's negative translation sends `φ.and ψ` to `¬¬g(φ) ∧ ¬¬g(ψ)`. -/
@[simp, grind =] lemma NegIntFormula.hollidayTrans_and {P : Type u} (φ ψ : NegIntFormula P) :
    (φ.and ψ).hollidayTrans = φ.hollidayTrans.neg.neg.and ψ.hollidayTrans.neg.neg := rfl

/-- Holliday's negative translation sends `φ.neg` to `¬¬¬g(φ)`. -/
@[simp, grind =] lemma NegIntFormula.hollidayTrans_neg {P : Type u} (φ : NegIntFormula P) :
    φ.neg.hollidayTrans = φ.hollidayTrans.neg.neg.neg := rfl

/-- Holliday's negative translation sends `φ.imp ψ` to `¬(g(φ) ∧ ¬g(ψ))`. -/
@[simp, grind =] lemma NegIntFormula.hollidayTrans_imp {P : Type u} (φ ψ : NegIntFormula P) :
    (φ.imp ψ).hollidayTrans = (φ.hollidayTrans.and ψ.hollidayTrans.neg).neg := rfl

/-- Holliday's negative translation sends `φ.or ψ` to `¬(¬g(φ) ∧ ¬g(ψ))`. -/
@[simp, grind =] lemma NegIntFormula.hollidayTrans_or {P : Type u} (φ ψ : NegIntFormula P) :
    (φ.or ψ).hollidayTrans = (φ.hollidayTrans.neg.and ψ.hollidayTrans.neg).neg := rfl

private lemma heyting_compl_inf_compl_eq_compl_compl_himp {H : Type*} [HeytingAlgebra H]
    (a b : H) : (a ⊓ bᶜ)ᶜ = (a ⇨ b)ᶜᶜ := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [compl_compl_himp_distrib, le_himp_iff, le_compl_iff_disjoint_right,
    le_compl_iff_disjoint_right, disjoint_iff, disjoint_iff]
  have h₁ : c ⊓ (a ⊓ bᶜ) = (c ⊓ bᶜ) ⊓ a := by ac_rfl
  have h₂ : c ⊓ aᶜᶜ ⊓ bᶜ = (c ⊓ bᶜ) ⊓ aᶜᶜ := by ac_rfl
  rw [h₁, h₂, ← disjoint_iff, ← le_compl_iff_disjoint_right]
  nth_rw 1 [← compl_compl_compl a]
  rw [le_compl_iff_disjoint_right, disjoint_iff]

private lemma compl_compl_eval_hollidayTrans {P : Type u} {H : Type*} [HeytingAlgebra H]
    (v : P → H) (φ : NegIntFormula P) :
    (φ.hollidayTrans.toIntFormula.eval v)ᶜᶜ = (φ.toIntFormula.eval v)ᶜᶜ := by
  induction φ with
  | var p => rfl
  | neg φ ih =>
    simp only [NegIntFormula.hollidayTrans_neg, NegIntFormula.toIntFormula_neg,
      IntFormula.eval_neg, compl_compl_compl]
    rw [← compl_compl_compl (φ.hollidayTrans.toIntFormula.eval v), ih, compl_compl_compl]
  | and φ ψ ihφ ihψ =>
    simp only [NegIntFormula.hollidayTrans_and, NegIntFormula.toIntFormula_and,
      NegIntFormula.toIntFormula_neg, IntFormula.eval_and, IntFormula.eval_neg]
    rw [compl_compl_inf_distrib, compl_compl_compl, compl_compl_compl, ihφ, ihψ,
      ← compl_compl_inf_distrib]
  | or φ ψ ihφ ihψ =>
    simp only [NegIntFormula.hollidayTrans_or, NegIntFormula.toIntFormula_or,
      NegIntFormula.toIntFormula_neg, NegIntFormula.toIntFormula_and, IntFormula.eval_neg,
      IntFormula.eval_and, IntFormula.eval_or]
    have h₁ : (φ.hollidayTrans.toIntFormula.eval v)ᶜ = (φ.toIntFormula.eval v)ᶜ := by
      rw [← compl_compl_compl (φ.hollidayTrans.toIntFormula.eval v), ihφ, compl_compl_compl]
    have h₂ : (ψ.hollidayTrans.toIntFormula.eval v)ᶜ = (ψ.toIntFormula.eval v)ᶜ := by
      rw [← compl_compl_compl (ψ.hollidayTrans.toIntFormula.eval v), ihψ, compl_compl_compl]
    rw [h₁, h₂, ← compl_sup, compl_compl_compl]
  | imp φ ψ ihφ ihψ =>
    simp only [NegIntFormula.hollidayTrans_imp, NegIntFormula.toIntFormula_imp,
      NegIntFormula.toIntFormula_neg, NegIntFormula.toIntFormula_and, IntFormula.eval_neg,
      IntFormula.eval_and, IntFormula.eval_imp]
    rw [heyting_compl_inf_compl_eq_compl_compl_himp, compl_compl_himp_distrib, ihφ, ihψ,
      ← compl_compl_himp_distrib, compl_compl_compl]

private lemma eval_hollidayTrans_of_not_var {P : Type u} {H : Type*} [HeytingAlgebra H]
    (v : P → H) {φ : NegIntFormula P}
    (h : match φ with | .var _ => False | _ => True) :
    φ.hollidayTrans.toIntFormula.eval v = (φ.toIntFormula.eval v)ᶜᶜ := by
  cases φ with
  | var _ => exact h.elim
  | neg ψ =>
    have ih := compl_compl_eval_hollidayTrans v ψ
    simp only [NegIntFormula.hollidayTrans_neg, NegIntFormula.toIntFormula_neg,
      IntFormula.eval_neg, compl_compl_compl]
    rw [← compl_compl_compl (ψ.hollidayTrans.toIntFormula.eval v), ih, compl_compl_compl]
  | and ψ₁ ψ₂ =>
    simp only [NegIntFormula.hollidayTrans_and, NegIntFormula.toIntFormula_and,
      NegIntFormula.toIntFormula_neg, IntFormula.eval_and, IntFormula.eval_neg]
    rw [compl_compl_eval_hollidayTrans v ψ₁, compl_compl_eval_hollidayTrans v ψ₂,
      ← compl_compl_inf_distrib]
  | or ψ₁ ψ₂ =>
    simp only [NegIntFormula.hollidayTrans_or, NegIntFormula.toIntFormula_or,
      NegIntFormula.toIntFormula_neg, NegIntFormula.toIntFormula_and, IntFormula.eval_neg,
      IntFormula.eval_and, IntFormula.eval_or]
    have h₁ : (ψ₁.hollidayTrans.toIntFormula.eval v)ᶜ = (ψ₁.toIntFormula.eval v)ᶜ := by
      rw [← compl_compl_compl (ψ₁.hollidayTrans.toIntFormula.eval v),
        compl_compl_eval_hollidayTrans v ψ₁, compl_compl_compl]
    have h₂ : (ψ₂.hollidayTrans.toIntFormula.eval v)ᶜ = (ψ₂.toIntFormula.eval v)ᶜ := by
      rw [← compl_compl_compl (ψ₂.hollidayTrans.toIntFormula.eval v),
        compl_compl_eval_hollidayTrans v ψ₂, compl_compl_compl]
    rw [h₁, h₂, ← compl_sup]
  | imp ψ₁ ψ₂ =>
    simp only [NegIntFormula.hollidayTrans_imp, NegIntFormula.toIntFormula_imp,
      NegIntFormula.toIntFormula_neg, NegIntFormula.toIntFormula_and, IntFormula.eval_neg,
      IntFormula.eval_and, IntFormula.eval_imp]
    rw [heyting_compl_inf_compl_eq_compl_compl_himp, compl_compl_himp_distrib,
      compl_compl_eval_hollidayTrans v ψ₁, compl_compl_eval_hollidayTrans v ψ₂,
      ← compl_compl_himp_distrib]

private lemma classicValid_iff_intProvable_hollidayTrans_of_not_var {P : Type u}
    (φ : NegIntFormula P) (h : match φ with | .var _ => False | _ => True) :
    φ.ClassicValid ↔ IntProvable ∅ φ.hollidayTrans.toIntFormula := by
  have hbiimp : IntProvable (∅ : Set (IntFormula P))
      (φ.hollidayTrans.toIntFormula.biimp φ.toIntFormula.kolmogorov) := by
    rw [IntProvable.iff_forall_eval_eq_top]
    intro H _ v _
    rw [IntFormula.eval_biimp_eq_top_iff, eval_hollidayTrans_of_not_var v h,
      IntFormula.eval_kolmogorov]
  rw [NegIntFormula.classicValid_iff_classicIntProvable,
    ClassicIntProvable.iff_intProvable_kolmogorov_of_context]
  exact ⟨.mp hbiimp.and_elim_right, .mp hbiimp.and_elim_left⟩

/-- Classical validity of `φ : NegIntFormula P` coincides with intuitionistic provability of
`φ.hollidayTrans.toIntFormula` from `∅`. -/
theorem classicValid_iff_intProvable_hollidayTrans {P : Type u} (φ : NegIntFormula P) :
    φ.ClassicValid ↔ IntProvable ∅ φ.hollidayTrans.toIntFormula := by
  cases φ with
  | var p =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (h Bool (fun _ ↦ false)) Bool.false_ne_true
    · exact absurd (h.eval_eq_top (v := fun _ ↦ false) (IntFormula.modelsTheory_empty _))
        Bool.false_ne_true
  | neg _ | and _ _ | or _ _ | imp _ _ =>
    exact classicValid_iff_intProvable_hollidayTrans_of_not_var _ trivial

/-- Holliday's topological interpretation evaluates every formula `φ` identically to the standard
topological evaluation of its negative translation `φ.hollidayTrans`. -/
theorem eval_hollidayTopo_eq_eval_standard_hollidayTrans {X : Type*} [TopologicalSpace X]
    {P : Type u} (v : P → TopologicalSpace.Opens X) (φ : NegIntFormula P) :
    (hollidayTopoInterpretation X).eval v φ =
      (standardNegTopoInterpretation X).eval v φ.hollidayTrans := by
  induction φ with
  | var p => rfl
  | neg φ ih =>
    simp only [NegTopoInterpretation.eval_neg, NegIntFormula.hollidayTrans_neg,
      hollidayTopoInterpretation_neg, regOpen_def, standardNegTopoInterpretation_neg, ih]
  | and φ ψ ihφ ihψ =>
    simp only [NegTopoInterpretation.eval_and, NegIntFormula.hollidayTrans_and,
      NegTopoInterpretation.eval_neg, hollidayTopoInterpretation_and, regOpen_def,
      standardNegTopoInterpretation_and, standardNegTopoInterpretation_neg, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [NegTopoInterpretation.eval_or, NegIntFormula.hollidayTrans_or,
      NegTopoInterpretation.eval_neg, NegTopoInterpretation.eval_and,
      hollidayTopoInterpretation_or, hollidayTopoInterpretation_neg,
      hollidayTopoInterpretation_and, regOpen_def, standardNegTopoInterpretation_neg,
      standardNegTopoInterpretation_and, ihφ, ihψ, compl_compl_compl]
  | imp φ ψ ihφ ihψ =>
    simp only [NegTopoInterpretation.eval_imp, NegIntFormula.hollidayTrans_imp,
      NegTopoInterpretation.eval_neg, NegTopoInterpretation.eval_and,
      hollidayTopoInterpretation_imp, hollidayTopoInterpretation_neg,
      hollidayTopoInterpretation_and, regOpen_def, standardNegTopoInterpretation_neg,
      standardNegTopoInterpretation_and, ihφ, ihψ, compl_compl_compl]
    have hreg : (((standardNegTopoInterpretation X).eval v φ.hollidayTrans)ᶜᶜ ⊓
        ((standardNegTopoInterpretation X).eval v ψ.hollidayTrans)ᶜ)ᶜᶜ =
        ((standardNegTopoInterpretation X).eval v φ.hollidayTrans ⊓
        ((standardNegTopoInterpretation X).eval v ψ.hollidayTrans)ᶜ)ᶜᶜ := by
      rw [compl_compl_inf_distrib, compl_compl_inf_distrib, compl_compl_compl]
    rw [← compl_compl_compl (_ ⊓ _), hreg, compl_compl_compl]

/-- Every classically valid formula evaluates to `⊤` under Holliday's topological interpretation
over any topological space `X`. -/
theorem eval_hollidayTopo_eq_top_of_classicValid {X : Type*} [TopologicalSpace X] {P : Type u}
    {φ : NegIntFormula P} (h : φ.ClassicValid) (v : P → TopologicalSpace.Opens X) :
    (hollidayTopoInterpretation X).eval v φ = ⊤ := by
  have hint := (classicValid_iff_intProvable_hollidayTrans φ).mp h
  rw [eval_hollidayTopo_eq_eval_standard_hollidayTrans, coe_eval_standardNegTopo_eq]
  exact hint.eval_eq_top (IntFormula.modelsTheory_empty v)

/-- Every intuitionistically provable formula evaluates to `⊤` under Holliday's topological
interpretation over any topological space `X`. -/
theorem eval_hollidayTopo_eq_top_of_intProvable {X : Type*} [TopologicalSpace X] {P : Type u}
    {φ : NegIntFormula P} (h : IntProvable ∅ φ.toIntFormula) (v : P → TopologicalSpace.Opens X) :
    (hollidayTopoInterpretation X).eval v φ = ⊤ :=
  eval_hollidayTopo_eq_top_of_classicValid
    ((NegIntFormula.classicValid_iff_classicIntProvable φ).mpr h.toClassic) v

/-! ### Separation from Standard Interpretation and Non-Consistency -/

/-- If `X` admits a non-regular open set `U` (`interior (closure U) ≠ U`), then Holliday's
interpretation on `X` differs from the standard topological interpretation. -/
theorem hollidayTopoInterpretation_ne_standard_of_exists_nonregular {X : Type*}
    [TopologicalSpace X]
    (hU : ∃ U : TopologicalSpace.Opens X, interior (closure (U : Set X)) ≠ U) :
    hollidayTopoInterpretation X ≠ standardNegTopoInterpretation X := by
  rcases hU with ⟨U, hne⟩
  intro heq
  have hand : (hollidayTopoInterpretation X).and U ⊤ =
      (standardNegTopoInterpretation X).and U ⊤ := by rw [heq]
  have hreg : regOpen U = U := by
    simpa [hollidayTopoInterpretation_and, regOpen_def] using hand
  exact hne (by rw [← coe_regOpen, hreg])

/-- On `ℝ` with the Euclidean topology, Holliday's interpretation differs from the standard
topological interpretation (witnessed by the dense proper open set `{0}ᶜ`). -/
theorem hollidayTopoInterpretation_real_ne_standard :
    hollidayTopoInterpretation ℝ ≠ standardNegTopoInterpretation ℝ := by
  refine hollidayTopoInterpretation_ne_standard_of_exists_nonregular
    ⟨⟨{0}ᶜ, isOpen_compl_singleton⟩, fun h ↦ ?_⟩
  have hdense : closure ({0}ᶜ : Set ℝ) = Set.univ := (dense_compl_singleton (0 : ℝ)).closure_eq
  dsimp at h
  rw [hdense, interior_univ] at h
  have hmem : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) := by rw [← h]; trivial
  exact hmem rfl

/-- The Alexandroff (Sierpiński) upper-set topology on `Fin 2`, whose open sets are the upward
closed subsets `{s : Set (Fin 2) | IsUpperSet s}`. -/
@[expose, instance_reducible]
def alexandroffFin2 : TopologicalSpace (Fin 2) where
  IsOpen s := IsUpperSet s
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ hs ht := hs.inter ht
  isOpen_sUnion _ hS := isUpperSet_sUnion hS

/-- On `Fin 2` equipped with the Alexandroff upper-set topology `alexandroffFin2`, Holliday's
interpretation differs from the standard topological interpretation. -/
theorem hollidayKripkeInterpretation_fin2_ne_standard :
    @hollidayTopoInterpretation (Fin 2) alexandroffFin2 ≠
      @standardNegTopoInterpretation (Fin 2) alexandroffFin2 := by
  let t : TopologicalSpace (Fin 2) := alexandroffFin2
  let s : Set (Fin 2) := {1}
  have hs : IsOpen s := fun a b hab ha ↦ by fin_cases a <;> fin_cases b <;> simp_all [s]
  let U : TopologicalSpace.Opens (Fin 2) := ⟨s, hs⟩
  refine hollidayTopoInterpretation_ne_standard_of_exists_nonregular ⟨U, fun h ↦ ?_⟩
  have h1 : (1 : Fin 2) ∈ closure s := subset_closure rfl
  have hopen : IsOpen (closure s)ᶜ := isClosed_closure.isOpen_compl
  have hcl : closure s = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    fin_cases x
    · by_contra h0
      exact (hopen (show (0 : Fin 2) ≤ 1 by decide) h0) h1
    · exact h1
  dsimp [U] at h
  rw [hcl, interior_univ] at h
  have h0 : (0 : Fin 2) ∈ s := by rw [← h]; trivial
  exact (by decide : (0 : Fin 2) ≠ 1) h0

/-- Whenever `X` contains a dense proper open subset `V`, Holliday's interpretation on `X` is not
consistent with intuitionistic propositional consequence over any nonempty variable carrier `P`. -/
theorem not_consistentWith_hollidayTopo_of_exists_dense_ne_top {X : Type*} [TopologicalSpace X]
    {P : Type u} [Nonempty P] {V : TopologicalSpace.Opens X}
    (hdense : closure (V : Set X) = Set.univ) (hne : V ≠ ⊤) :
    ¬ (hollidayTopoInterpretation X).ConsistentWith (IntProvable (P := P)) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  intro hcons
  let I := hollidayTopoInterpretation X
  let ψ : NegIntFormula P := ((NegIntFormula.var p).imp (.var p)).imp (.var p)
  have hint : IntProvable (NegIntFormula.toIntFormula '' ({ψ} : Set (NegIntFormula P)))
      (NegIntFormula.var p).toIntFormula :=
    .mp (.hyp (Set.mem_image_of_mem _ (Set.mem_singleton ψ)))
      (IntProvable.imp_refl (IntFormula.var p))
  have hsub := hcons {ψ} (.var p) hint (fun _ ↦ V)
  have hregV : regOpen V = ⊤ := by
    ext x
    simp [hdense]
  have hnegV : I.neg V = ⊥ := by
    rw [hollidayTopoInterpretation_neg, hregV, compl_top]
  have himpV : ∀ U : TopologicalSpace.Opens X, I.imp U V = ⊤ := fun U ↦ by
    rw [hollidayTopoInterpretation_imp, hnegV, hollidayTopoInterpretation_and,
      show regOpen (⊥ : TopologicalSpace.Opens X) = ⊥ by simp [regOpen_def],
      inf_bot_eq, hollidayTopoInterpretation_neg,
      show regOpen (⊥ : TopologicalSpace.Opens X) = ⊥ by simp [regOpen_def], compl_bot]
  have heval : I.eval (fun _ ↦ V) ψ = ⊤ := by
    simp only [ψ, NegTopoInterpretation.eval_imp]
    exact himpV _
  have huniv : Set.univ ⊆ (V : Set X) := by
    intro x _
    refine hsub ?_
    dsimp only [I] at heval
    simp [heval]
  exact hne (TopologicalSpace.Opens.ext (Set.eq_univ_of_univ_subset huniv))

/-- Explicit Modus Ponens failure on any space `X` with a dense proper open subset `V`:
setting `v(p) = ⊤` and `v(q) = V` gives `⟦p⟧_v = ⟦p → q⟧_v = ⊤` while `⟦q⟧_v = V ≠ ⊤`. -/
theorem hollidayTopo_mp_counterexample {X : Type*} [TopologicalSpace X]
    {P : Type u} {p q : P} (hpq : p ≠ q)
    {V : TopologicalSpace.Opens X} (hdense : closure (V : Set X) = Set.univ) (hne : V ≠ ⊤) :
    ∃ v : P → TopologicalSpace.Opens X,
      (hollidayTopoInterpretation X).eval v (.var p) = ⊤ ∧
        (hollidayTopoInterpretation X).eval v ((NegIntFormula.var p).imp (.var q)) = ⊤ ∧
        (hollidayTopoInterpretation X).eval v (.var q) ≠ ⊤ := by
  classical
  let v : P → TopologicalSpace.Opens X := fun x ↦ if x = p then ⊤ else V
  have hV : Vᶜᶜ = ⊤ := by
    apply TopologicalSpace.Opens.ext
    rw [coe_compl_compl_opens, hdense, interior_univ, TopologicalSpace.Opens.coe_top]
  have hVc : Vᶜ = ⊥ := by
    rw [← compl_compl_compl V, hV, compl_top]
  refine ⟨v, ?_, ?_, ?_⟩
  · simp [v]
  · simp only [NegTopoInterpretation.eval_imp, NegTopoInterpretation.eval_var, v, ite_true,
      ite_eq_right (fun h ↦ (hpq.symm h).elim), hollidayTopoInterpretation, regOpen_def,
      hVc, compl_top, compl_bot, inf_bot_eq]
  · simp [v, hpq.symm, hne]

/-- Holliday's topological interpretation on `ℝ` is not consistent with intuitionistic
propositional consequence over any nonempty variable carrier `P`. -/
theorem not_consistentWith_hollidayTopo_real {P : Type u} [Nonempty P] :
    ¬ (hollidayTopoInterpretation ℝ).ConsistentWith (IntProvable (P := P)) := by
  let V : TopologicalSpace.Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hdense : closure (V : Set ℝ) = Set.univ := (dense_compl_singleton (0 : ℝ)).closure_eq
  have hne : V ≠ ⊤ := fun h ↦ by
    have hmem : (0 : ℝ) ∈ (V : Set ℝ) := by rw [h]; trivial
    exact hmem rfl
  exact not_consistentWith_hollidayTopo_of_exists_dense_ne_top hdense hne

/-! ### Source Discrepancy Counterexamples -/

/-- Literal implication clause from the source
(`I^{\Omega(X)}(\neg)(I^{\Omega(X)}(\land)(I^{\Omega(X)}(\neg)(U), V))`),
which applies `I^{\Omega(X)}(\neg)` to `U` rather than `V`. -/
@[expose] def literalWes3cImp (X : Type*) [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) : TopologicalSpace.Opens X :=
  (hollidayTopoInterpretation X).neg
    ((hollidayTopoInterpretation X).and ((hollidayTopoInterpretation X).neg U) V)

/-- Definitional unfolding of `literalWes3cImp`. -/
@[simp, grind =] lemma literalWes3cImp_apply (X : Type*) [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    literalWes3cImp X U V =
      (hollidayTopoInterpretation X).neg
        ((hollidayTopoInterpretation X).and ((hollidayTopoInterpretation X).neg U) V) :=
  rfl

/-- Topological interpretation obtained by using the literal implication clause `literalWes3cImp X`
in place of `(hollidayTopoInterpretation X).imp`. -/
@[expose] def literalWes3cInterpretation (X : Type*) [TopologicalSpace X] :
    NegTopoInterpretation X where
  neg := (hollidayTopoInterpretation X).neg
  and := (hollidayTopoInterpretation X).and
  or := (hollidayTopoInterpretation X).or
  imp := literalWes3cImp X

/-- Implication under `literalWes3cInterpretation X` is `literalWes3cImp X`. -/
@[simp, grind =] lemma literalWes3cInterpretation_imp (X : Type*) [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (literalWes3cInterpretation X).imp U V = literalWes3cImp X U V := rfl

/-- Counterexample refuting theorem-validity for the literal implication clause `literalWes3cImp`:
on `Fin 2` with the discrete topology `⊥`, the intuitionistic theorem `p₀ → (p₁ → p₀)` fails to
evaluate to `⊤` under `literalWes3cInterpretation`. -/
theorem erratum_wes3c_counterexample :
    ∃ (φ : NegIntFormula ℕ) (v : ℕ → @TopologicalSpace.Opens (Fin 2) ⊥),
      IntProvable ∅ φ.toIntFormula ∧
        (@literalWes3cInterpretation (Fin 2) ⊥).eval v φ ≠ ⊤ := by
  let t : TopologicalSpace (Fin 2) := ⊥
  let φ : NegIntFormula ℕ := (NegIntFormula.var 0).imp ((NegIntFormula.var 1).imp (.var 0))
  let v : ℕ → @TopologicalSpace.Opens (Fin 2) t := fun n ↦ if n = 0 then ⊥ else ⊤
  refine ⟨φ, v, ?_, fun htop ↦ ?_⟩
  · exact IntProvable.axI1 (IntFormula.var 0) (IntFormula.var 1)
  · have hbot : (@literalWes3cInterpretation (Fin 2) t).eval v φ = ⊥ := by
      simp [φ, v, literalWes3cImp, hollidayTopoInterpretation_neg, hollidayTopoInterpretation_and,
        regOpen_def]
    rw [hbot] at htop
    have h0 : (0 : Fin 2) ∈ (⊥ : @TopologicalSpace.Opens (Fin 2) t) := by
      rw [htop]
      trivial
    exact h0

private lemma hollidayTopoInterpretation_eq_standard_of_forall_regular {X : Type*}
    [TopologicalSpace X] (hreg : ∀ U : TopologicalSpace.Opens X, regOpen U = U) :
    hollidayTopoInterpretation X = standardNegTopoInterpretation X := by
  ext U V
  · rw [hollidayTopoInterpretation_neg, hreg U, standardNegTopoInterpretation_neg]
  · rw [hollidayTopoInterpretation_and, hreg U, hreg V, standardNegTopoInterpretation_and]
  · simp only [hollidayTopoInterpretation_or, hollidayTopoInterpretation_and,
      hollidayTopoInterpretation_neg, hreg]
    rw [standardNegTopoInterpretation_or, ← compl_sup, ← regOpen_def, hreg (U ⊔ V)]
  · simp only [hollidayTopoInterpretation_imp, hollidayTopoInterpretation_and,
      hollidayTopoInterpretation_neg, hreg]
    rw [standardNegTopoInterpretation_imp, heyting_compl_inf_compl_eq_compl_compl_himp,
      ← regOpen_def, hreg (U ⇨ V)]

/-- Counterexample refuting the unqualified inequality
`I^{\Omega(X)} \neq I^{\Omega(X)}_{\mathrm{st}}` for arbitrary topological spaces: on `Fin 2` with
the discrete topology `⊥`, every open set is regular open, so Holliday's interpretation coincides
with the standard interpretation. -/
theorem erratum_ex28b_discrete_counterexample :
    @hollidayTopoInterpretation (Fin 2) ⊥ = @standardNegTopoInterpretation (Fin 2) ⊥ := by
  let t : TopologicalSpace (Fin 2) := ⊥
  have hd : @DiscreteTopology (Fin 2) t := ⟨rfl⟩
  refine @hollidayTopoInterpretation_eq_standard_of_forall_regular (Fin 2) t fun U ↦ ?_
  ext x
  rw [@coe_regOpen (Fin 2) t, (@isClosed_discrete (Fin 2) t hd (U : Set (Fin 2))).closure_eq,
    U.isOpen.interior_eq]

/-- Second counterexample refuting the unqualified inequality
`I^{\Omega(X)} \neq I^{\Omega(X)}_{\mathrm{st}}`: on `Fin 2` with the indiscrete topology `⊤`,
every open set is `⊥` or `⊤` (hence regular open), so Holliday's interpretation coincides with the
standard interpretation. -/
theorem erratum_ex28b_indiscrete_counterexample :
    @hollidayTopoInterpretation (Fin 2) ⊤ = @standardNegTopoInterpretation (Fin 2) ⊤ := by
  let t : TopologicalSpace (Fin 2) := ⊤
  have hi : @IndiscreteTopology (Fin 2) t := ⟨rfl⟩
  refine @hollidayTopoInterpretation_eq_standard_of_forall_regular (Fin 2) t fun U ↦ ?_
  rcases @TopologicalSpace.Opens.eq_bot_or_top (Fin 2) t hi U with rfl | rfl <;>
    simp [regOpen_def]

end Papers.arxiv_2207_14705
