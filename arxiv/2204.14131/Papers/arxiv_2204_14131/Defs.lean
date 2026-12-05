module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.Probability

import Mathlib.Data.Fintype.Order
import Mathlib.Order.Atoms.Finite

/-!
# Compound Conditionals: Core Syntax and Conditional Probabilities

This module formalizes the foundational syntactic and probabilistic structures from Section 3 and
Appendix A1 of Tommaso Flaminio, Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo,
*"Compound conditionals as random quantities and Boolean algebras"* (`arXiv:2204.14131`):

1. **Events, atoms, classical interpretations, and compound conditional terms**: for a finite
   nontrivial Boolean algebra `A`, atoms `Atom A = {a : A // IsAtom a}` correspond bijectively to
   Boolean algebra homomorphisms `BoundedLatticeHom A Bool` (`atomEquivBoolHom`). Basic
   conditionals `BasicCond A = A × {b : A // b ≠ ⊥}` generate the free term algebra
   `CondTerm A = FreeBooleanAlgebra.Term (BasicCond A)` (`\mathbb{T}(A)`), with variable set
   `condSet t` (`Cond(t)`) and antecedent disjunction `antecedentJoin t` (`\mathbf{b}(t)`).
2. **Axiomatic conditional probabilities (`CondProb`, Appendix A1)**: finitely additive
   conditional probabilities `P : A × A' → ℝ` represented via `condMeasure : NonBot A →
   BooleanAlgebra.ProbMeasure A` satisfying `P(b | b) = 1` and the chain multiplication law
   `P(a ⊓ b | c) = P(a | b ⊓ c) * P(b | c)` whenever `b ⊓ c ≠ ⊥`, together with the Bayesian
   constructor `CondProb.ofStrictlyPositive`.

## Main declarations

- `Papers.«arxiv-2204.14131».Atom`, `Papers.«arxiv-2204.14131».Models`,
  `Papers.«arxiv-2204.14131».atomEquivBoolHom`
- `Papers.«arxiv-2204.14131».NonBot`, `Papers.«arxiv-2204.14131».BasicCond`,
  `Papers.«arxiv-2204.14131».CondTerm`, `Papers.«arxiv-2204.14131».basicTerm`,
  `Papers.«arxiv-2204.14131».condSet`, `Papers.«arxiv-2204.14131».antecedentJoin`,
  `Papers.«arxiv-2204.14131».antecedentJoinNonBot`
- `Papers.«arxiv-2204.14131».CondProb`, `Papers.«arxiv-2204.14131».CondProb.eval`,
  `Papers.«arxiv-2204.14131».CondProb.uncondMeasure`,
  `Papers.«arxiv-2204.14131».CondProb.ofStrictlyPositive`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 3 (`\label{secDefinitions}`, lines 457–480): `Atom`, `Models`, `atomEquivBoolHom`,
    `NonBot`, `BasicCond`, `CondTerm`, `basicTerm`, `condSet`, `antecedentJoin`.
  - Appendix A1 (lines 1263–1276): `CondProb`, `CondProb.eval`, `CondProb.uncondMeasure`,
    `CondProb.ofStrictlyPositive`.
-/

public section

namespace Papers.arxiv_2204_14131

/-! ### Atoms, interpretations, and compound conditional terms -/

section Syntax

/-- The set of atoms `\mathrm{at}(\mathbf{A})` of a Boolean algebra `A`, serving as the space
`\Omega` of classical interpretations. -/
abbrev Atom (A : Type*) [BooleanAlgebra A] := {a : A // IsAtom a}

/-- Non-bottom events `A' = A \setminus \{\bot\}` permitted as antecedents of conditionals. -/
abbrev NonBot (A : Type*) [BooleanAlgebra A] := {b : A // b ≠ ⊥}

/-- Basic conditional events `(a \mid b) \in A \mid A'` with `a \in A` and `b \in A'`. -/
abbrev BasicCond (A : Type*) [BooleanAlgebra A] := A × NonBot A

/-- The free term algebra `\mathbb{T}(A)` of compound conditionals generated from basic
conditionals `A \mid A'` over `(\land, \lor, \neg, \bot, \top)`. -/
abbrev CondTerm (A : Type*) [BooleanAlgebra A] := FreeBooleanAlgebra.Term (BasicCond A)

section ModelsAndHom

variable {A : Type*} [BooleanAlgebra A]

/-- Satisfaction relation `w \models a` (`w.1 ≤ a`) between an atom `w : Atom A` and an event
`a : A`. -/
def Models (w : Atom A) (a : A) : Prop := w.1 ≤ a

/-- Definitional unfolding of `Models`. -/
lemma models_def (w : Atom A) (a : A) : Models w a = (w.1 ≤ a) := by rfl

/-- Characterization of `Models w a` as `w.1 ≤ a`. -/
@[grind =]
theorem models_iff {w : Atom A} {a : A} : Models w a ↔ w.1 ≤ a := Iff.rfl

/-- Monotonicity of atom satisfaction `Models`. -/
theorem Models.mono {w : Atom A} {a b : A} (h : a ≤ b) (hw : Models w a) : Models w b :=
  le_trans hw h

@[simp]
theorem models_top (w : Atom A) : Models w ⊤ := le_top

@[simp]
theorem not_models_bot (w : Atom A) : ¬ Models w ⊥ := fun h ↦ w.2.ne_bot (le_bot_iff.mp h)

@[simp, grind =]
theorem models_inf_iff {w : Atom A} {a b : A} :
    Models w (a ⊓ b) ↔ Models w a ∧ Models w b :=
  le_inf_iff

@[simp, grind =]
theorem models_sup_iff {w : Atom A} {a b : A} :
    Models w (a ⊔ b) ↔ Models w a ∨ Models w b :=
  BooleanAlgebra.isAtom_le_sup_iff w.2

@[simp, grind =]
theorem models_compl_iff {w : Atom A} {a : A} : Models w aᶜ ↔ ¬ Models w a := by
  refine ⟨fun hc ha ↦ w.2.ne_bot (le_bot_iff.mp ((le_inf ha hc).trans inf_compl_eq_bot.le)),
    fun hna ↦ (BooleanAlgebra.isAtom_iff_le_or_le_compl.mp w.2).2 a |>.resolve_left hna⟩

end ModelsAndHom

/-- Identification of the set of atoms `\mathrm{at}(\mathbf{A})` of a finite Boolean algebra `A`
with the set of Boolean algebra homomorphisms `BoundedLatticeHom A Bool`. -/
noncomputable def atomEquivBoolHom (A : Type*) [BooleanAlgebra A] [Finite A] :
    Atom A ≃ BoundedLatticeHom A Bool where
  toFun w :=
    { toFun := fun a ↦
        let _ := Classical.propDecidable (Models w a)
        decide (Models w a)
      map_sup' := fun a b ↦ by
        classical
        change decide (Models w (a ⊔ b)) = (decide (Models w a) || decide (Models w b))
        rw [models_sup_iff]
        by_cases ha : Models w a <;> by_cases hb : Models w b <;> simp [ha, hb]
      map_inf' := fun a b ↦ by
        classical
        change decide (Models w (a ⊓ b)) = (decide (Models w a) && decide (Models w b))
        rw [models_inf_iff]
        by_cases ha : Models w a <;> by_cases hb : Models w b <;> simp [ha, hb]
      map_top' := by
        classical
        change decide (Models w ⊤) = true
        simp
      map_bot' := by
        classical
        change decide (Models w ⊥) = false
        simp }
  invFun φ :=
    let _ : Fintype A := Fintype.ofFinite A
    let s : Finset A := Finset.univ.filter fun a ↦ φ a = true
    have hs_mem : ∀ a ∈ s, φ a = true := fun a ha ↦ (Finset.mem_filter.mp ha).2
    have hφ_inf : φ (s.inf id) = true := by
      rw [map_finset_inf]
      change s.inf (fun a ↦ φ a) = ⊤
      rw [Finset.inf_eq_top_iff]
      exact hs_mem
    have hne : s.inf id ≠ ⊥ := fun hbot ↦ by
      rw [hbot, map_bot] at hφ_inf
      exact Bool.false_ne_true hφ_inf
    ⟨s.inf id, BooleanAlgebra.isAtom_iff_le_or_le_compl.mpr ⟨hne, fun x ↦ by
      by_cases hx : φ x = true
      · left
        exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      · right
        have hxc : φ xᶜ = true := by
          have htop : (φ x || φ xᶜ) = true := by
            change φ x ⊔ φ xᶜ = ⊤
            rw [← map_sup, sup_compl_eq_top, map_top]
          cases hfx : φ x <;> simp_all
        exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ xᶜ, hxc⟩)⟩⟩
  left_inv w := by
    classical
    let _ : Fintype A := Fintype.ofFinite A
    apply Subtype.ext
    change (Finset.univ.filter fun a : A ↦ decide (Models w a) = true).inf id = w.1
    refine le_antisymm ?_ ?_
    · exact Finset.inf_le (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w.1, decide_eq_true le_rfl⟩)
    · refine Finset.le_inf fun a ha ↦ ?_
      exact of_decide_eq_true (Finset.mem_filter.mp ha).2
  right_inv φ := by
    classical
    let _ : Fintype A := Fintype.ofFinite A
    ext a
    change decide ((Finset.univ.filter fun x : A ↦ φ x = true).inf id ≤ a) = φ a
    by_cases hφa : φ a = true
    · rw [hφa, decide_eq_true_iff]
      exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hφa⟩)
    · have hfalse : φ a = false := Bool.eq_false_iff.mpr hφa
      rw [hfalse, decide_eq_false_iff_not]
      intro hle
      have hφ_inf : φ ((Finset.univ.filter fun x : A ↦ φ x = true).inf id) = true := by
        rw [map_finset_inf]
        change (Finset.univ.filter fun x : A ↦ φ x = true).inf (fun x ↦ φ x) = ⊤
        rw [Finset.inf_eq_top_iff]
        exact fun x hx ↦ (Finset.mem_filter.mp hx).2
      have hmono : φ ((Finset.univ.filter fun x : A ↦ φ x = true).inf id) ≤ φ a :=
        OrderHomClass.mono φ hle
      rw [hφ_inf, hfalse] at hmono
      exact absurd hmono (by decide)

section Terms

variable {A : Type*} [BooleanAlgebra A]

@[simp, grind =]
theorem atomEquivBoolHom_apply_eq_true [Finite A] (w : Atom A) (a : A) :
    atomEquivBoolHom A w a = true ↔ Models w a := by
  classical
  change decide (Models w a) = true ↔ _
  exact decide_eq_true_iff

@[simp, grind =]
theorem atomEquivBoolHom_apply_eq_false [Finite A] (w : Atom A) (a : A) :
    atomEquivBoolHom A w a = false ↔ ¬ Models w a := by
  classical
  change decide (Models w a) = false ↔ _
  exact decide_eq_false_iff_not

/-- Construct the atomic term `(a \mid b) \in \mathbb{T}(A)` from `a : A` and `b : NonBot A`. -/
def basicTerm (a : A) (b : NonBot A) : CondTerm A := .var (a, b)

/-- Definitional unfolding of `basicTerm`. -/
lemma basicTerm_def (a : A) (b : NonBot A) : basicTerm a b = .var (a, b) := by rfl

/-- The finite set `Cond(t)` of basic conditionals occurring in `t \in \mathbb{T}(A)`. -/
noncomputable def condSet (t : CondTerm A) : Finset (BasicCond A) := t.vars

/-- Definitional unfolding of `condSet`. -/
lemma condSet_def (t : CondTerm A) : condSet t = t.vars := by rfl

@[simp, grind =]
theorem condSet_var (c : BasicCond A) : condSet (.var c) = {c} := by rfl

@[simp, grind =]
theorem condSet_basicTerm (a : A) (b : NonBot A) : condSet (basicTerm a b) = {(a, b)} := by rfl

@[simp, grind =]
theorem condSet_bot : condSet (.bot : CondTerm A) = ∅ := by rfl

@[simp, grind =]
theorem condSet_top : condSet (.top : CondTerm A) = ∅ := by rfl

@[simp, grind =]
theorem condSet_compl (t : CondTerm A) : condSet (.compl t) = condSet t := by rfl

@[simp, grind =]
theorem mem_condSet_inf {t₁ t₂ : CondTerm A} {c : BasicCond A} :
    c ∈ condSet (.inf t₁ t₂) ↔ c ∈ condSet t₁ ∨ c ∈ condSet t₂ := by
  rw [condSet_def, condSet_def, condSet_def, FreeBooleanAlgebra.Term.mem_vars_inf]

@[simp, grind =]
theorem mem_condSet_sup {t₁ t₂ : CondTerm A} {c : BasicCond A} :
    c ∈ condSet (.sup t₁ t₂) ↔ c ∈ condSet t₁ ∨ c ∈ condSet t₂ := by
  rw [condSet_def, condSet_def, condSet_def, FreeBooleanAlgebra.Term.mem_vars_sup]

theorem condSet_inf [DecidableEq A] (t₁ t₂ : CondTerm A) :
    condSet (.inf t₁ t₂) = condSet t₁ ∪ condSet t₂ := by
  ext c; simp

theorem condSet_sup [DecidableEq A] (t₁ t₂ : CondTerm A) :
    condSet (.sup t₁ t₂) = condSet t₁ ∪ condSet t₂ := by
  ext c; simp

/-- The disjunction `\mathbf{b}(t) = b_1 \lor \dots \lor b_n` of antecedents in `Cond(t)`,
taken to be `\top` when `Cond(t) = \emptyset` (the case of the constants `1` and `0`). -/
noncomputable def antecedentJoin (t : CondTerm A) : A :=
  let _ := Classical.propDecidable (condSet t = ∅)
  if condSet t = ∅ then ⊤ else (condSet t).sup (fun c ↦ c.2.1)

/-- Definitional unfolding of `antecedentJoin`. -/
lemma antecedentJoin_def (t : CondTerm A) :
    antecedentJoin t =
      let _ := Classical.propDecidable (condSet t = ∅)
      if condSet t = ∅ then ⊤ else (condSet t).sup (fun c ↦ c.2.1) := by
  rfl

theorem antecedentJoin_of_condSet_empty {t : CondTerm A} (h : condSet t = ∅) :
    antecedentJoin t = ⊤ := by
  rw [antecedentJoin_def]
  simp only [h, ↓reduceIte]

theorem antecedentJoin_eq_sup_of_nonempty {t : CondTerm A} (ht : (condSet t).Nonempty) :
    antecedentJoin t = (condSet t).sup (fun c ↦ c.2.1) := by
  rw [antecedentJoin_def]
  simp only [ht.ne_empty, ↓reduceIte]

@[simp, grind =]
theorem antecedentJoin_bot : antecedentJoin (.bot : CondTerm A) = ⊤ :=
  antecedentJoin_of_condSet_empty condSet_bot

@[simp, grind =]
theorem antecedentJoin_top : antecedentJoin (.top : CondTerm A) = ⊤ :=
  antecedentJoin_of_condSet_empty condSet_top

@[simp, grind =]
theorem antecedentJoin_var (c : BasicCond A) : antecedentJoin (.var c) = c.2.1 := by
  have hc : (condSet (.var c)).Nonempty := by
    rw [condSet_var]
    exact ⟨c, Finset.mem_singleton_self c⟩
  rw [antecedentJoin_eq_sup_of_nonempty hc, condSet_var, Finset.sup_singleton]

@[simp, grind =]
theorem antecedentJoin_basicTerm (a : A) (b : NonBot A) :
    antecedentJoin (basicTerm a b) = b.1 := by
  rw [basicTerm_def, antecedentJoin_var]

@[simp, grind =]
theorem antecedentJoin_compl (t : CondTerm A) :
    antecedentJoin (.compl t) = antecedentJoin t := by
  rw [antecedentJoin_def, antecedentJoin_def, condSet_compl]

theorem le_antecedentJoin_of_mem {t : CondTerm A} {c : BasicCond A} (hc : c ∈ condSet t) :
    c.2.1 ≤ antecedentJoin t := by
  rw [antecedentJoin_eq_sup_of_nonempty ⟨c, hc⟩]
  exact Finset.le_sup (f := fun d : BasicCond A ↦ d.2.1) hc

theorem antecedentJoin_inf_of_nonempty {t₁ t₂ : CondTerm A}
    (h₁ : (condSet t₁).Nonempty) (h₂ : (condSet t₂).Nonempty) :
    antecedentJoin (.inf t₁ t₂) = antecedentJoin t₁ ⊔ antecedentJoin t₂ := by
  classical
  have h₁₂ : (condSet (.inf t₁ t₂)).Nonempty := by
    rw [condSet_inf]; exact h₁.mono Finset.subset_union_left
  rw [antecedentJoin_eq_sup_of_nonempty h₁₂, antecedentJoin_eq_sup_of_nonempty h₁,
    antecedentJoin_eq_sup_of_nonempty h₂, condSet_inf, Finset.sup_union]

theorem antecedentJoin_sup_of_nonempty {t₁ t₂ : CondTerm A}
    (h₁ : (condSet t₁).Nonempty) (h₂ : (condSet t₂).Nonempty) :
    antecedentJoin (.sup t₁ t₂) = antecedentJoin t₁ ⊔ antecedentJoin t₂ := by
  classical
  have h₁₂ : (condSet (.sup t₁ t₂)).Nonempty := by
    rw [condSet_sup]; exact h₁.mono Finset.subset_union_left
  rw [antecedentJoin_eq_sup_of_nonempty h₁₂, antecedentJoin_eq_sup_of_nonempty h₁,
    antecedentJoin_eq_sup_of_nonempty h₂, condSet_sup, Finset.sup_union]

theorem antecedentJoin_le_of_condSet_subset {t₁ t₂ : CondTerm A}
    (hne : (condSet t₁).Nonempty) (hsub : condSet t₁ ⊆ condSet t₂) :
    antecedentJoin t₁ ≤ antecedentJoin t₂ := by
  rw [antecedentJoin_eq_sup_of_nonempty hne,
    antecedentJoin_eq_sup_of_nonempty (hne.mono hsub)]
  exact Finset.sup_mono hsub

theorem antecedentJoin_ne_bot [Nontrivial A] (t : CondTerm A) : antecedentJoin t ≠ ⊥ := by
  by_cases h : condSet t = ∅
  · rw [antecedentJoin_of_condSet_empty h]; exact top_ne_bot
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact fun hbot ↦ c.2.2 (le_bot_iff.mp ((le_antecedentJoin_of_mem hc).trans hbot.le))

/-- Bundle `antecedentJoin t` as an element of `NonBot A` when `A` is nontrivial. -/
noncomputable def antecedentJoinNonBot [Nontrivial A] (t : CondTerm A) : NonBot A :=
  ⟨antecedentJoin t, antecedentJoin_ne_bot t⟩

@[simp, grind =]
theorem coe_antecedentJoinNonBot [Nontrivial A] (t : CondTerm A) :
    (antecedentJoinNonBot t).1 = antecedentJoin t := by rfl

end Terms

end Syntax

/-! ### Axiomatic conditional probabilities (Appendix A1) -/

section CondProbSection

/-- A finitely additive conditional probability `P : A \times A' → [0, 1]` on a Boolean algebra
`A`:
1. `P(\cdot \mid b)` is a finitely additive probability measure on `A` for each `b \in A'`,
2. `P(b \mid b) = 1` for each `b \in A'`,
3. `P(a \land b \mid c) = P(a \mid b \land c) \cdot P(b \mid c)` for all `a \in A` and
   `b, c \in A'` with `b \land c \neq \bot`. -/
@[ext]
structure CondProb (A : Type*) [BooleanAlgebra A] where
  /-- The conditional probability measure `P(\cdot \mid b)` for each `b \in A'`. -/
  condMeasure : NonBot A → BooleanAlgebra.ProbMeasure A
  /-- Self-conditioning axiom `P(b \mid b) = 1`. -/
  condMeasure_self (b : NonBot A) : condMeasure b b.1 = 1
  /-- Multiplicative chain axiom `P(a \land b \mid c) = P(a \mid b \land c) \cdot P(b \mid c)`. -/
  mul_rule (a : A) (b c : NonBot A) (hbc : b.1 ⊓ c.1 ≠ ⊥) :
    condMeasure c (a ⊓ b.1) = condMeasure ⟨b.1 ⊓ c.1, hbc⟩ a * condMeasure c b.1

namespace CondProb

variable {A : Type*} [BooleanAlgebra A]

/-- Evaluate `P(a \mid b)` for `a : A` and `b : NonBot A`. -/
def eval (P : CondProb A) (a : A) (b : NonBot A) : ℝ := P.condMeasure b a

/-- Definitional unfolding of `CondProb.eval`. -/
lemma eval_def (P : CondProb A) (a : A) (b : NonBot A) :
    P.eval a b = P.condMeasure b a := by rfl

@[simp, grind =]
theorem eval_bot (P : CondProb A) (b : NonBot A) : P.eval ⊥ b = 0 :=
  (P.condMeasure b).map_bot

@[simp, grind =]
theorem eval_top (P : CondProb A) (b : NonBot A) : P.eval ⊤ b = 1 :=
  (P.condMeasure b).map_top

@[simp, grind =]
theorem eval_self (P : CondProb A) (b : NonBot A) : P.eval b.1 b = 1 :=
  P.condMeasure_self b

theorem eval_nonneg (P : CondProb A) (a : A) (b : NonBot A) : 0 ≤ P.eval a b :=
  (P.condMeasure b).nonneg a

theorem eval_le_one (P : CondProb A) (a : A) (b : NonBot A) : P.eval a b ≤ 1 :=
  (P.condMeasure b).le_one a

theorem eval_mem_Icc (P : CondProb A) (a : A) (b : NonBot A) : P.eval a b ∈ Set.Icc 0 1 :=
  (P.condMeasure b).mem_Icc a

theorem eval_compl (P : CondProb A) (a : A) (b : NonBot A) : P.eval aᶜ b = 1 - P.eval a b :=
  (P.condMeasure b).map_compl a

theorem eval_sup_disjoint (P : CondProb A) {a₁ a₂ : A} (h : Disjoint a₁ a₂) (b : NonBot A) :
    P.eval (a₁ ⊔ a₂) b = P.eval a₁ b + P.eval a₂ b :=
  (P.condMeasure b).map_sup_disjoint h

theorem eval_sup (P : CondProb A) (a₁ a₂ : A) (b : NonBot A) :
    P.eval (a₁ ⊔ a₂) b = P.eval a₁ b + P.eval a₂ b - P.eval (a₁ ⊓ a₂) b :=
  (P.condMeasure b).map_sup a₁ a₂

theorem eval_mono (P : CondProb A) {a₁ a₂ : A} (h : a₁ ≤ a₂) (b : NonBot A) :
    P.eval a₁ b ≤ P.eval a₂ b :=
  (P.condMeasure b).mono h

theorem eval_eq_zero_of_disjoint (P : CondProb A) {a : A} {b : NonBot A}
    (h : Disjoint a b.1) : P.eval a b = 0 := by
  have h1 : P.eval (a ⊔ b.1) b = P.eval a b + P.eval b.1 b := P.eval_sup_disjoint h b
  have hle : P.eval (a ⊔ b.1) b ≤ 1 := P.eval_le_one _ b
  rw [P.eval_self] at h1
  linarith [P.eval_nonneg a b]

theorem eval_eq_one_of_le (P : CondProb A) {a : A} {b : NonBot A} (h : b.1 ≤ a) :
    P.eval a b = 1 :=
  le_antisymm (P.eval_le_one a b) (P.eval_self b ▸ P.eval_mono h b)

theorem eval_inf_right (P : CondProb A) (a : A) (b : NonBot A) :
    P.eval (a ⊓ b.1) b = P.eval a b := by
  have hpart := (P.condMeasure b).map_inf_add_map_inf_compl a b.1
  have hzero : P.eval (a ⊓ b.1ᶜ) b = 0 :=
    P.eval_eq_zero_of_disjoint (disjoint_compl_left.mono_left inf_le_right)
  rw [← eval_def, ← eval_def, ← eval_def] at hpart
  linarith

theorem eval_eq_zero_of_not_models (P : CondProb A) {w : Atom A} {b : NonBot A}
    (hw : ¬ Models w b.1) : P.eval w.1 b = 0 :=
  P.eval_eq_zero_of_disjoint
    ((BooleanAlgebra.isAtom_iff_le_or_disjoint.mp w.2).2 b.1 |>.resolve_left hw)

theorem eval_eq_sum_atoms [Finite A] (P : CondProb A) (a : A) (b : NonBot A) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    P.eval a b =
      ∑ w : Atom A,
        let _ := Classical.propDecidable (Models w a)
        if Models w a then P.eval w.1 b else 0 := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  have ha : (BooleanAlgebra.atomsBelow a).sup Subtype.val = a :=
    BooleanAlgebra.sup_atomsBelow a
  rw [eval_def]
  have hsum : (P.condMeasure b) a =
      ∑ w : Atom A,
        let _ := Classical.propDecidable (Models w a)
        if Models w a then P.eval w.1 b else 0 := by
    conv_lhs => rw [← ha]
    rw [(P.condMeasure b).map_finset_sup_disjoint (BooleanAlgebra.atomsBelow a) Subtype.val
      (BooleanAlgebra.pairwise_disjoint_atom.set_pairwise _)]
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp [BooleanAlgebra.mem_atomsBelow, models_iff]
  exact hsum

theorem sum_atoms_eq_one [Finite A] (P : CondProb A) (b : NonBot A) :
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    ∑ w : Atom A, P.eval w.1 b = 1 := by
  classical
  let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
  have h := P.eval_eq_sum_atoms ⊤ b
  simpa using h.symm

theorem eval_inf_mul_of_le (P : CondProb A) (a : A) {b c : NonBot A} (hbc : b.1 ≤ c.1) :
    P.eval (a ⊓ b.1) c = P.eval a b * P.eval b.1 c := by
  have hinf : b.1 ⊓ c.1 = b.1 := inf_eq_left.mpr hbc
  have hne : b.1 ⊓ c.1 ≠ ⊥ := hinf.symm ▸ b.2
  have hm := P.mul_rule a b c hne
  rw [← eval_def, ← eval_def, ← eval_def] at hm
  have hsub : (⟨b.1 ⊓ c.1, hne⟩ : NonBot A) = b := Subtype.ext hinf
  rwa [hsub] at hm

theorem eval_mul_of_le (P : CondProb A) {a : A} {b c : NonBot A} (hab : a ≤ b.1)
    (hbc : b.1 ≤ c.1) : P.eval a c = P.eval a b * P.eval b.1 c := by
  have h1 := P.eval_inf_mul_of_le a hbc
  rwa [inf_eq_left.mpr hab] at h1

/-- Unconditional probability `P(\cdot) = P(\cdot \mid \top)` induced by `P : CondProb A`
when `A` is nontrivial. -/
def uncondMeasure [Nontrivial A] (P : CondProb A) : BooleanAlgebra.ProbMeasure A :=
  P.condMeasure ⟨⊤, top_ne_bot⟩

/-- Definitional unfolding of `CondProb.uncondMeasure`. -/
lemma uncondMeasure_def [Nontrivial A] (P : CondProb A) :
    P.uncondMeasure = P.condMeasure ⟨⊤, top_ne_bot⟩ := by rfl

theorem uncondMeasure_apply [Nontrivial A] (P : CondProb A) (a : A) :
    P.uncondMeasure a = P.eval a ⟨⊤, top_ne_bot⟩ := by rfl

/-- Construct a conditional probability `P(a \mid b) = p(a \sqcap b) / p(b)` from a strictly
positive unconditional probability `p : BooleanAlgebra.ProbMeasure A`. -/
noncomputable def ofStrictlyPositive (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) : CondProb A where
  condMeasure b :=
    { toFun := fun a ↦ p.condProb a b.1
      map_bot' := p.condProb_bot_left b.1
      nonneg' := fun a ↦ p.condProb_nonneg a b.1
      map_sup_disjoint' := fun {a₁ a₂} hd ↦ by
        rw [p.condProb_def, p.condProb_def, p.condProb_def, inf_sup_right,
          p.map_sup_disjoint (hd.mono inf_le_left inf_le_left), add_div]
      map_top' := by
        rw [p.condProb_def, top_inf_eq, div_self (hp.map_pos_iff.mpr b.2).ne'] }
  condMeasure_self b := p.condProb_self (hp.map_pos_iff.mpr b.2)
  mul_rule a b c hbc := by
    change p.condProb (a ⊓ b.1) c.1 = p.condProb a (b.1 ⊓ c.1) * p.condProb b.1 c.1
    have hpb : 0 < p (b.1 ⊓ c.1) := hp.map_pos_iff.mpr hbc
    have hpc : 0 < p c.1 := hp.map_pos_iff.mpr c.2
    rw [p.condProb_def, p.condProb_def, p.condProb_def, ← inf_assoc]
    field_simp [hpb.ne', hpc.ne']

@[simp, grind =]
theorem eval_ofStrictlyPositive (p : BooleanAlgebra.ProbMeasure A) (hp : p.IsStrictlyPositive)
    (a : A) (b : NonBot A) :
    (ofStrictlyPositive p hp).eval a b = p.condProb a b.1 := by rfl

end CondProb

end CondProbSection

end Papers.arxiv_2204_14131
