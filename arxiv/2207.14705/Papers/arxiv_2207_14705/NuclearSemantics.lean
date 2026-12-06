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

public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.Order.Sublocale

import PaperLib.Order.Frame.Nucleus
import Mathlib.Order.Zorn

/-!
# Nuclear, Kripke, Beth, and Dragalin Semantics for Intuitionistic Propositional Logic

Formalization of Sections 2.1 and 2.2 (Definitions 2.1 and 2.2, and Examples 2.3–2.5) of
Haotian Tong and Dag Westerståhl, *"Carnap's problem for intuitionistic propositional logic"*
(`arXiv:2207.14705`), under standard Lean axioms.

## Main declarations

- `IntuitionisticInterpretation`, `Valuation`, `IntuitionisticInterpretation.eval`,
  `IntuitionisticInterpretation.ConsistentWith`,
  `IntuitionisticInterpretation.eval_eq_univ_of_entails_empty`:
  intuitionistic possible-worlds interpretations over a poset `(X, ≤)`, compositional evaluation in
  `UpperSet X`, and consistency with a consequence relation.
- `NuclearInterpretation`, `fixedUpperSet`, `NuclearInterpretation.toIntuitionistic`,
  `NuclearInterpretation.eval`, `NuclearInterpretation.coe_eval_eq_toIntuitionistic_eval`,
  `NuclearInterpretation.ConsistentWith`, `standardNuclearInterpretation`,
  `standardNuclearInterpretation_consistentWith_intProvable`:
  nuclear interpretations on `(X, j)` for `j : Nucleus (OrderDual (UpperSet X))`, explicit carrier
  formulas for the standard nuclear interpretation, and soundness with respect to `IntProvable`.
- `kripkeNucleus`, `KripkeInterpretation`, `standardKripkeInterpretation`,
  `mem_eval_standardKripke_iff`:
  Kripke semantics via the identity nucleus `⊥`, and exact equivalence with `IntFormula.Forces`.
- `IsBethPath`, `bethNucleus`, `mem_bethNucleus_iff`, `mem_bethNucleus_iff_maximalChain`,
  `BethInterpretation`, `standardBethInterpretation`:
  Beth semantics via the Beth nucleus on `OrderDual (UpperSet X)` and its maximal-chain
  characterization via Zorn's lemma.
- `DragalinFrame`, `dragalinNucleus`, `mem_dragalinNucleus_iff`, `DragalinInterpretation`,
  `standardDragalinInterpretation`, `kripkeDragalinFrame`, `dragalinNucleus_kripkeDragalinFrame`,
  `bethDragalinFrame`, `dragalinNucleus_bethDragalinFrame`:
  Dragalin development frames, the Dragalin nucleus, embeddings of Kripke and Beth frames into
  Dragalin frames, and a strict separation `kripkeNucleus < bethNucleus` on `Order.ForkPoset`.

## Source correspondence

- `Carnap_s_problem_for_IL.tex`:
  - Section 2.1: `IntuitionisticInterpretation`, `Valuation`,
    `IntuitionisticInterpretation.eval`, `IntuitionisticInterpretation.ConsistentWith`,
    `IntuitionisticInterpretation.eval_eq_univ_of_entails_empty`.
  - Section 2.1: `NuclearInterpretation`, `fixedUpperSet`,
    `NuclearInterpretation.toIntuitionistic`, `NuclearInterpretation.eval`,
    `NuclearInterpretation.coe_eval_eq_toIntuitionistic_eval`,
    `NuclearInterpretation.ConsistentWith`, `standardNuclearInterpretation`,
    `coe_standardNuclear_bot`, `coe_standardNuclear_and`, `coe_standardNuclear_or`,
    `mem_standardNuclear_imp_iff`, `standardNuclearInterpretation_consistentWith_intProvable`.
  - Section 2.2: `kripkeNucleus`, `KripkeInterpretation`,
    `standardKripkeInterpretation`, `mem_eval_standardKripke_iff`.
  - Section 2.2 (Example 2.4): `IsBethPath`, `bethNucleus`, `mem_bethNucleus_iff`,
    `mem_bethNucleus_iff_maximalChain`, `BethInterpretation`, `standardBethInterpretation`.
  - Section 2.2 (Example 2.5): `DragalinFrame`, `dragalinNucleus`, `mem_dragalinNucleus_iff`,
    `DragalinInterpretation`, `standardDragalinInterpretation`, `kripkeDragalinFrame`,
    `dragalinNucleus_kripkeDragalinFrame`, `bethDragalinFrame`,
    `dragalinNucleus_bethDragalinFrame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14705

/-! ### Intuitionistic Interpretations and Consistency -/

section IntuitionisticInterpretations

/-- An intuitionistic interpretation of the propositional connectives on a poset `(X, ≤)`,
assigning upper sets to `⊥`, binary connectives, and atomic valuations (named `atom` rather than
`at` to avoid colliding with Lean's `at` keyword). -/
@[ext]
structure IntuitionisticInterpretation (X : Type*) [PartialOrder X] where
  /-- Interpretation of falsum `⊥` as an upper set of `X`. -/
  bot : UpperSet X
  /-- Interpretation of conjunction `∧` on upper sets of `X`. -/
  and : UpperSet X → UpperSet X → UpperSet X
  /-- Interpretation of disjunction `∨` on upper sets of `X`. -/
  or : UpperSet X → UpperSet X → UpperSet X
  /-- Interpretation of implication `→` on upper sets of `X`. -/
  imp : UpperSet X → UpperSet X → UpperSet X
  /-- Atomic modifier applied to the valuation of each propositional variable. -/
  atom : UpperSet X → UpperSet X

/-- A valuation on a poset `(X, ≤)` assigns an upper set of `X` to each propositional variable
in `P`. -/
abbrev Valuation (P X : Type*) [PartialOrder X] := P → UpperSet X

namespace IntuitionisticInterpretation

variable {P X : Type*} [PartialOrder X]

/-- Compositional semantic value `eval I v φ : UpperSet X` of a formula `φ : IntFormula P`
under an intuitionistic interpretation `I` and valuation `v`. -/
@[expose] def eval (I : IntuitionisticInterpretation X) (v : Valuation P X) :
    IntFormula P → UpperSet X
  | .var p => I.atom (v p)
  | .bot => I.bot
  | .and φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .or φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .imp φ ψ => I.imp (I.eval v φ) (I.eval v ψ)

/-- Semantic value of an atomic variable `var p` under `IntuitionisticInterpretation.eval`. -/
@[simp, grind =]
lemma eval_var (I : IntuitionisticInterpretation X) (v : Valuation P X) (p : P) :
    I.eval v (.var p) = I.atom (v p) := rfl

/-- Semantic value of falsum `bot` under `IntuitionisticInterpretation.eval`. -/
@[simp, grind =]
lemma eval_bot (I : IntuitionisticInterpretation X) (v : Valuation P X) :
    I.eval v .bot = I.bot := rfl

/-- Semantic value of a conjunction `φ.and ψ` under `IntuitionisticInterpretation.eval`. -/
@[simp, grind =]
lemma eval_and (I : IntuitionisticInterpretation X) (v : Valuation P X)
    (φ ψ : IntFormula P) :
    I.eval v (φ.and ψ) = I.and (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of a disjunction `φ.or ψ` under `IntuitionisticInterpretation.eval`. -/
@[simp, grind =]
lemma eval_or (I : IntuitionisticInterpretation X) (v : Valuation P X)
    (φ ψ : IntFormula P) :
    I.eval v (φ.or ψ) = I.or (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of an implication `φ.imp ψ` under `IntuitionisticInterpretation.eval`. -/
@[simp, grind =]
lemma eval_imp (I : IntuitionisticInterpretation X) (v : Valuation P X)
    (φ ψ : IntFormula P) :
    I.eval v (φ.imp ψ) = I.imp (I.eval v φ) (I.eval v ψ) := rfl

/-- An intuitionistic interpretation `I` is consistent with a consequence relation `entails` if
whenever `entails Γ φ`, every valuation `v` satisfies `⋂ ψ ∈ Γ, I.eval v ψ ⊆ I.eval v φ`. -/
@[expose] def ConsistentWith (I : IntuitionisticInterpretation X)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
    ∀ v : Valuation P X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X)

/-- Definitional unfolding of `IntuitionisticInterpretation.ConsistentWith`. -/
lemma consistentWith_def (I : IntuitionisticInterpretation X)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails =
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ v : Valuation P X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X) := rfl

/-- Special case of consistency on theorems: if `I` is consistent with `entails` and
`entails ∅ φ`, then `I.eval v φ` covers all of `X` (`Set.univ`) for every valuation `v`. -/
theorem eval_eq_univ_of_entails_empty {I : IntuitionisticInterpretation X}
    {entails : Set (IntFormula P) → IntFormula P → Prop}
    (hI : I.ConsistentWith entails) {φ : IntFormula P} (hφ : entails ∅ φ)
    (v : Valuation P X) : (I.eval v φ : Set X) = Set.univ := by
  simpa using hI ∅ φ hφ v

end IntuitionisticInterpretation

end IntuitionisticInterpretations

/-! ### Nuclear Interpretations and Standard Nuclear Semantics -/

section NuclearInterpretations

/-- A nuclear interpretation on `(X, j)` for a nucleus `j : Nucleus (OrderDual (UpperSet X))`,
interpreting falsum and the binary connectives on the sublocale `j.toSublocale` of `j`-fixed
upper sets. -/
@[ext]
structure NuclearInterpretation {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) where
  /-- Interpretation of falsum `⊥` in `j.toSublocale`. -/
  bot : j.toSublocale
  /-- Interpretation of conjunction `∧` in `j.toSublocale`. -/
  and : j.toSublocale → j.toSublocale → j.toSublocale
  /-- Interpretation of disjunction `∨` in `j.toSublocale`. -/
  or : j.toSublocale → j.toSublocale → j.toSublocale
  /-- Interpretation of implication `→` in `j.toSublocale`. -/
  imp : j.toSublocale → j.toSublocale → j.toSublocale

/-- Canonical projection sending an upper set `U : UpperSet X` to its `j`-closure in the
sublocale `j.toSublocale`. -/
@[expose] def fixedUpperSet {X : Type*} [PartialOrder X] (j : Nucleus (OrderDual (UpperSet X)))
    (U : UpperSet X) : j.toSublocale :=
  j.toSublocale.restrict (OrderDual.toDual U)

/-- The underlying element of `fixedUpperSet j U` in `OrderDual (UpperSet X)` is
`j (OrderDual.toDual U)`. -/
@[simp, grind =]
lemma coe_fixedUpperSet {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) (U : UpperSet X) :
    ((fixedUpperSet j U : j.toSublocale) : OrderDual (UpperSet X)) =
      j (OrderDual.toDual U) := by
  simp [fixedUpperSet]

/-- Applying `fixedUpperSet j` to the underlying upper set of `A : j.toSublocale` recovers `A`. -/
@[simp, grind =]
lemma fixedUpperSet_coe {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) (A : j.toSublocale) :
    fixedUpperSet j (OrderDual.ofDual A.val) = A :=
  Sublocale.restrict_of_mem A.2

namespace NuclearInterpretation

variable {P X : Type*} [PartialOrder X] {j : Nucleus (OrderDual (UpperSet X))}

/-- View a `NuclearInterpretation j` as an `IntuitionisticInterpretation X` with atomic map
`U ↦ j U`. -/
@[expose] def toIntuitionistic (I : NuclearInterpretation j) :
    IntuitionisticInterpretation X where
  bot := OrderDual.ofDual I.bot.val
  and U V := OrderDual.ofDual (I.and (fixedUpperSet j U) (fixedUpperSet j V)).val
  or U V := OrderDual.ofDual (I.or (fixedUpperSet j U) (fixedUpperSet j V)).val
  imp U V := OrderDual.ofDual (I.imp (fixedUpperSet j U) (fixedUpperSet j V)).val
  atom U := OrderDual.ofDual (j (OrderDual.toDual U))

/-- Compositional semantic value `I.eval v φ : j.toSublocale` of `φ : IntFormula P` under a
nuclear interpretation `I` and valuation `v : Valuation P X`. -/
@[expose] def eval (I : NuclearInterpretation j) (v : Valuation P X) :
    IntFormula P → j.toSublocale
  | .var p => fixedUpperSet j (v p)
  | .bot => I.bot
  | .and φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .or φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .imp φ ψ => I.imp (I.eval v φ) (I.eval v ψ)

/-- Semantic value of an atomic variable `var p` under `NuclearInterpretation.eval`. -/
@[simp, grind =]
lemma eval_var (I : NuclearInterpretation j) (v : Valuation P X) (p : P) :
    I.eval v (.var p) = fixedUpperSet j (v p) := rfl

/-- Semantic value of falsum `bot` under `NuclearInterpretation.eval`. -/
@[simp, grind =]
lemma eval_bot (I : NuclearInterpretation j) (v : Valuation P X) :
    I.eval v .bot = I.bot := rfl

/-- Semantic value of a conjunction `φ.and ψ` under `NuclearInterpretation.eval`. -/
@[simp, grind =]
lemma eval_and (I : NuclearInterpretation j) (v : Valuation P X) (φ ψ : IntFormula P) :
    I.eval v (φ.and ψ) = I.and (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of a disjunction `φ.or ψ` under `NuclearInterpretation.eval`. -/
@[simp, grind =]
lemma eval_or (I : NuclearInterpretation j) (v : Valuation P X) (φ ψ : IntFormula P) :
    I.eval v (φ.or ψ) = I.or (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of an implication `φ.imp ψ` under `NuclearInterpretation.eval`. -/
@[simp, grind =]
lemma eval_imp (I : NuclearInterpretation j) (v : Valuation P X) (φ ψ : IntFormula P) :
    I.eval v (φ.imp ψ) = I.imp (I.eval v φ) (I.eval v ψ) := rfl

/-- Evaluating `φ` in `j.toSublocale` via `I.eval v φ` agrees with evaluating `φ` via
`I.toIntuitionistic.eval v φ`. -/
theorem coe_eval_eq_toIntuitionistic_eval (I : NuclearInterpretation j) (v : Valuation P X)
    (φ : IntFormula P) :
    OrderDual.ofDual (I.eval v φ).val = I.toIntuitionistic.eval v φ := by
  induction φ with
  | var p =>
    rw [eval_var, coe_fixedUpperSet]
    rfl
  | bot => rfl
  | and φ ψ ih₁ ih₂ =>
    rw [eval_and, IntuitionisticInterpretation.eval_and, ← ih₁, ← ih₂]
    dsimp only [toIntuitionistic]
    rw [fixedUpperSet_coe, fixedUpperSet_coe]
  | or φ ψ ih₁ ih₂ =>
    rw [eval_or, IntuitionisticInterpretation.eval_or, ← ih₁, ← ih₂]
    dsimp only [toIntuitionistic]
    rw [fixedUpperSet_coe, fixedUpperSet_coe]
  | imp φ ψ ih₁ ih₂ =>
    rw [eval_imp, IntuitionisticInterpretation.eval_imp, ← ih₁, ← ih₂]
    dsimp only [toIntuitionistic]
    rw [fixedUpperSet_coe, fixedUpperSet_coe]

/-- A nuclear interpretation `I` is consistent with `entails` if its induced intuitionistic
interpretation `I.toIntuitionistic` is consistent with `entails`. -/
@[expose] def ConsistentWith (I : NuclearInterpretation j)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  I.toIntuitionistic.ConsistentWith entails

/-- Definitional unfolding of `NuclearInterpretation.ConsistentWith`. -/
lemma consistentWith_def (I : NuclearInterpretation j)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails = I.toIntuitionistic.ConsistentWith entails := rfl

/-- Pointwise set-theoretic characterization of `NuclearInterpretation.ConsistentWith` in terms
of `NuclearInterpretation.eval`. -/
theorem consistentWith_iff (I : NuclearInterpretation j)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails ↔
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ v : Valuation P X,
          (⋂ ψ ∈ Γ, ((OrderDual.ofDual (I.eval v ψ).val : UpperSet X) : Set X)) ⊆
            ((OrderDual.ofDual (I.eval v φ).val : UpperSet X) : Set X) := by
  simp only [ConsistentWith, IntuitionisticInterpretation.ConsistentWith,
    coe_eval_eq_toIntuitionistic_eval]

end NuclearInterpretation

/-- The standard nuclear interpretation on `(X, j)`, using the Heyting algebra operations
`⊥`, `⊓`, `⊔`, `⇨` of the sublocale `j.toSublocale`. -/
@[expose] def standardNuclearInterpretation {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) : NuclearInterpretation j where
  bot := ⊥
  and := (· ⊓ ·)
  or := (· ⊔ ·)
  imp := (· ⇨ ·)

section StandardNuclearFormulas

variable {X : Type*} [PartialOrder X] (j : Nucleus (OrderDual (UpperSet X)))
  (A B : j.toSublocale)

/-- The bottom element of `standardNuclearInterpretation j` has underlying value `j ⊥`. -/
@[simp, grind =]
theorem coe_standardNuclear_bot :
    ((standardNuclearInterpretation j).bot.val : OrderDual (UpperSet X)) = j ⊥ := by
  change ((⊥ : j.toSublocale) : OrderDual (UpperSet X)) = j ⊥
  rw [Sublocale.coe_bot_carrier, Nucleus.toNucleus_toSublocale]

/-- Conjunction in `standardNuclearInterpretation j` has underlying carrier equal to the
set-theoretic intersection of the carriers. -/
@[simp, grind =]
theorem coe_standardNuclear_and :
    ((OrderDual.ofDual ((standardNuclearInterpretation j).and A B).val : UpperSet X) : Set X) =
      ((OrderDual.ofDual A.val : UpperSet X) : Set X) ∩
        ((OrderDual.ofDual B.val : UpperSet X) : Set X) := by
  change ((OrderDual.ofDual (A ⊓ B).val : UpperSet X) : Set X) = _
  rw [Sublocale.coe_inf]
  change ((OrderDual.ofDual A.val ⊔ OrderDual.ofDual B.val : UpperSet X) : Set X) = _
  rw [UpperSet.coe_sup]

/-- Disjunction in `standardNuclearInterpretation j` has underlying value `j (A.val ⊔ B.val)`. -/
@[simp, grind =]
theorem coe_standardNuclear_or :
    ((standardNuclearInterpretation j).or A B).val = j (A.val ⊔ B.val) := by
  change (A ⊔ B).val = j (A.val ⊔ B.val)
  have h : j.toSublocale.restrict (A.val ⊔ B.val) = A ⊔ B := by
    rw [map_sup, Sublocale.restrict_of_mem A.2, Sublocale.restrict_of_mem B.2]
  have h1 : (j.toSublocale.restrict (A.val ⊔ B.val)).val = j (A.val ⊔ B.val) := by
    rw [Nucleus.restrict_toSublocale]
  rw [← h1, h]

/-- Membership in the implication `A ⇨ B` of `standardNuclearInterpretation j` is Kripke-style
upward implication between the underlying upper sets. -/
@[grind =]
theorem mem_standardNuclear_imp_iff (x : X) :
    x ∈ (OrderDual.ofDual ((standardNuclearInterpretation j).imp A B).val : UpperSet X) ↔
      ∀ y, x ≤ y → y ∈ (OrderDual.ofDual A.val : UpperSet X) →
        y ∈ (OrderDual.ofDual B.val : UpperSet X) := by
  change x ∈ (OrderDual.ofDual (A ⇨ B).val : UpperSet X) ↔ _
  rw [Sublocale.coe_himp, ← UpperSet.le_Ici]
  change OrderDual.toDual (UpperSet.Ici x) ≤ A.val ⇨ B.val ↔ _
  rw [le_himp_iff]
  change OrderDual.ofDual B.val ≤ UpperSet.Ici x ⊔ OrderDual.ofDual A.val ↔ _
  rw [← UpperSet.coe_subset_coe, UpperSet.coe_sup, UpperSet.coe_Ici]
  simp only [Set.subset_def, Set.mem_inter_iff, Set.mem_Ici, SetLike.mem_coe, and_imp]

end StandardNuclearFormulas

private lemma eval_standardNuclear_eq_intFormula_eval {P X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) (v : Valuation P X) (φ : IntFormula P) :
    (standardNuclearInterpretation j).eval v φ =
      φ.eval (fun p ↦ fixedUpperSet j (v p)) := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_and, IntFormula.eval_and, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_or, IntFormula.eval_or, ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_imp, IntFormula.eval_imp, ih₁, ih₂]; rfl

private lemma carrier_subset_of_le_sublocale {X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} {A B : j.toSublocale} (hle : A ≤ B) :
    ((OrderDual.ofDual A.val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual B.val : UpperSet X) : Set X) :=
  hle

private lemma carrier_top_sublocale {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) :
    ((OrderDual.ofDual (⊤ : j.toSublocale).val : UpperSet X) : Set X) = Set.univ := by
  rw [Sublocale.coe_top_carrier, OrderDual.ofDual_top, UpperSet.coe_bot]

/-- Soundness of the standard nuclear interpretation: for every poset `X` and nucleus `j`,
`standardNuclearInterpretation j` is consistent with intuitionistic provability `IntProvable`. -/
theorem standardNuclearInterpretation_consistentWith_intProvable (P X : Type*) [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) :
    (standardNuclearInterpretation j).ConsistentWith (IntProvable (P := P)) := by
  rw [NuclearInterpretation.consistentWith_iff]
  intro Γ φ hprov v
  let E : IntFormula P → j.toSublocale := (standardNuclearInterpretation j).eval v
  have hax : ∀ {α : IntFormula P}, IntProvable (∅ : Set (IntFormula P)) α →
      (⋂ ψ ∈ Γ, ((OrderDual.ofDual (E ψ).val : UpperSet X) : Set X)) ⊆
        ((OrderDual.ofDual (E α).val : UpperSet X) : Set X) := by
    intro α h0 x _
    have htop : E α = ⊤ := by
      dsimp only [E]
      rw [eval_standardNuclear_eq_intFormula_eval]
      exact h0.eval_eq_top (IntFormula.modelsTheory_empty _)
    rw [htop, carrier_top_sublocale]
    trivial
  induction hprov with
  | hyp hmem => exact Set.biInter_subset_of_mem hmem
  | @mp χ ψ _ _ ih₁ ih₂ =>
    intro x hx
    have hmem : x ∈ ((OrderDual.ofDual ((E χ ⇨ E ψ) ⊓ E χ).val : UpperSet X) : Set X) := by
      change x ∈ ((OrderDual.ofDual ((standardNuclearInterpretation j).and
        ((standardNuclearInterpretation j).imp (E χ) (E ψ)) (E χ)).val : UpperSet X) : Set X)
      rw [coe_standardNuclear_and]
      exact ⟨ih₁ hx, ih₂ hx⟩
    exact carrier_subset_of_le_sublocale himp_inf_le hmem
  | axI1 a b => exact hax (IntProvable.axI1 a b)
  | axI2 a b c => exact hax (IntProvable.axI2 a b c)
  | axC1 a b => exact hax (IntProvable.axC1 a b)
  | axC2 a b => exact hax (IntProvable.axC2 a b)
  | axC3 a b => exact hax (IntProvable.axC3 a b)
  | axD1 a b => exact hax (IntProvable.axD1 a b)
  | axD2 a b => exact hax (IntProvable.axD2 a b)
  | axD3 a b c => exact hax (IntProvable.axD3 a b c)
  | axEFQ a => exact hax (IntProvable.axEFQ a)

end NuclearInterpretations

/-! ### Example 2.3: Kripke Semantics -/

section KripkeSemantics

/-- The Kripke nucleus on a poset `X` is the identity nucleus `⊥` on `OrderDual (UpperSet X)`. -/
@[expose] def kripkeNucleus (X : Type*) [PartialOrder X] : Nucleus (OrderDual (UpperSet X)) := ⊥

/-- Definitional unfolding of `kripkeNucleus`. -/
lemma kripkeNucleus_def (X : Type*) [PartialOrder X] :
    kripkeNucleus X = ⊥ := rfl

/-- Pointwise action of `kripkeNucleus X`: it fixes every upper set. -/
@[simp, grind =]
lemma kripkeNucleus_apply (X : Type*) [PartialOrder X] (U : OrderDual (UpperSet X)) :
    kripkeNucleus X U = U := rfl

/-- A Kripke interpretation on a poset `X` is a nuclear interpretation for `kripkeNucleus X`. -/
abbrev KripkeInterpretation (X : Type*) [PartialOrder X] :=
  NuclearInterpretation (kripkeNucleus X)

/-- The standard Kripke interpretation on a poset `X`. -/
@[expose] def standardKripkeInterpretation (X : Type*) [PartialOrder X] : KripkeInterpretation X :=
  standardNuclearInterpretation (kripkeNucleus X)

/-- Soundness of `standardKripkeInterpretation X` with respect to `IntProvable`. -/
theorem standardKripkeInterpretation_consistentWith_intProvable (P X : Type*) [PartialOrder X] :
    (standardKripkeInterpretation X).ConsistentWith (IntProvable (P := P)) :=
  standardNuclearInterpretation_consistentWith_intProvable P X (kripkeNucleus X)

/-- Exact correspondence between evaluation in `standardKripkeInterpretation X` and Kripke
forcing `IntFormula.Forces`. -/
theorem mem_eval_standardKripke_iff {P X : Type*} [PartialOrder X] (v : Valuation P X)
    (φ : IntFormula P) (x : X) :
    x ∈ (OrderDual.ofDual ((standardKripkeInterpretation X).eval v φ).val : UpperSet X) ↔
      IntFormula.Forces v x φ := by
  induction φ generalizing x with
  | var p => simp [standardKripkeInterpretation]
  | bot =>
    change x ∈ (OrderDual.ofDual
      (standardNuclearInterpretation (kripkeNucleus X)).bot.val : UpperSet X) ↔ False
    rw [coe_standardNuclear_bot, kripkeNucleus_apply, OrderDual.ofDual_bot]
    simp
  | and φ ψ ih₁ ih₂ =>
    change x ∈ (OrderDual.ofDual ((standardNuclearInterpretation (kripkeNucleus X)).and
      ((standardKripkeInterpretation X).eval v φ)
      ((standardKripkeInterpretation X).eval v ψ)).val : UpperSet X) ↔ _
    rw [← SetLike.mem_coe, coe_standardNuclear_and, Set.mem_inter_iff, SetLike.mem_coe,
      SetLike.mem_coe, ih₁ x, ih₂ x, IntFormula.forces_and]
  | or φ ψ ih₁ ih₂ =>
    change x ∈ (OrderDual.ofDual ((standardNuclearInterpretation (kripkeNucleus X)).or
      ((standardKripkeInterpretation X).eval v φ)
      ((standardKripkeInterpretation X).eval v ψ)).val : UpperSet X) ↔ _
    rw [coe_standardNuclear_or, kripkeNucleus_apply]
    change x ∈ (OrderDual.ofDual _ ⊓ OrderDual.ofDual _ : UpperSet X) ↔ _
    rw [UpperSet.mem_inf_iff, ih₁ x, ih₂ x, IntFormula.forces_or]
  | imp φ ψ ih₁ ih₂ =>
    change x ∈ (OrderDual.ofDual ((standardNuclearInterpretation (kripkeNucleus X)).imp
      ((standardKripkeInterpretation X).eval v φ)
      ((standardKripkeInterpretation X).eval v ψ)).val : UpperSet X) ↔ _
    rw [mem_standardNuclear_imp_iff]
    simp only [ih₁, ih₂, IntFormula.forces_imp]

end KripkeSemantics

/-! ### Example 2.4: Beth Semantics -/

section BethSemantics

/-- A Beth path in a poset `(X, ≤)` is a chain `C : Set X` closed under upper bounds
(`upperBounds C ⊆ C`). -/
@[expose] def IsBethPath (X : Type*) [PartialOrder X] (C : Set X) : Prop :=
  IsChain (· ≤ ·) C ∧ upperBounds C ⊆ C

/-- Definitional unfolding of `IsBethPath`. -/
lemma isBethPath_def (X : Type*) [PartialOrder X] (C : Set X) :
    IsBethPath X C = (IsChain (· ≤ ·) C ∧ upperBounds C ⊆ C) := rfl

/-- Characterization of `IsBethPath X C`. -/
@[grind =]
lemma isBethPath_iff {X : Type*} [PartialOrder X] {C : Set X} :
    IsBethPath X C ↔ IsChain (· ≤ ·) C ∧ upperBounds C ⊆ C := Iff.rfl

private lemma isBethPath_insert_inter_Ici {X : Type*} [PartialOrder X] {C : Set X}
    (hC : IsBethPath X C) {x y : X} (hxy : x ≤ y) (hy : y ∈ C) :
    IsBethPath X (insert x (C ∩ Set.Ici y)) := by
  refine ⟨?_, ?_⟩
  · refine (hC.1.mono Set.inter_subset_left).insert fun b hb _ ↦ Or.inl (hxy.trans hb.2)
  · intro u hu
    have huC : u ∈ C := by
      refine hC.2 fun c hc ↦ ?_
      rcases hC.1.total hc hy with hcy | hyc
      · exact hcy.trans (hu (Set.mem_insert_of_mem x ⟨hy, le_rfl⟩))
      · exact hu (Set.mem_insert_of_mem x ⟨hc, hyc⟩)
    exact Set.mem_insert_of_mem x ⟨huC, hu (Set.mem_insert_of_mem x ⟨hy, le_rfl⟩)⟩

/-- Upper set of worlds `x : X` whose every Beth path intersects a given upper set `U`. -/
@[expose] def bethUpperSet {X : Type*} [PartialOrder X] (U : UpperSet X) : UpperSet X where
  carrier := {x : X | ∀ C : Set X, IsBethPath X C → x ∈ C → (C ∩ (U : Set X)).Nonempty}
  upper' x y hxy hx C hC hyC := by
    obtain ⟨w, hwC', hwU⟩ := hx (insert x (C ∩ Set.Ici y))
      (isBethPath_insert_inter_Ici hC hxy hyC) (Set.mem_insert _ _)
    rcases Set.mem_insert_iff.mp hwC' with rfl | hw
    · exact ⟨y, hyC, U.upper hxy hwU⟩
    · exact ⟨w, hw.1, hwU⟩

/-- The Beth nucleus on a poset `X`, sending an upper set `U` to the set of points `x : X`
such that every Beth path through `x` intersects `U`. -/
@[expose] def bethNucleus (X : Type*) [PartialOrder X] : Nucleus (OrderDual (UpperSet X)) where
  toFun U := OrderDual.toDual (bethUpperSet (OrderDual.ofDual U))
  map_inf' U V := by
    apply OrderDual.ofDual_inj.mp
    ext x
    change (∀ C, IsBethPath X C → x ∈ C →
        (C ∩ (((OrderDual.ofDual U : UpperSet X) : Set X) ∩
          ((OrderDual.ofDual V : UpperSet X) : Set X))).Nonempty) ↔
      (∀ C, IsBethPath X C → x ∈ C →
          (C ∩ ((OrderDual.ofDual U : UpperSet X) : Set X)).Nonempty) ∧
        (∀ C, IsBethPath X C → x ∈ C →
          (C ∩ ((OrderDual.ofDual V : UpperSet X) : Set X)).Nonempty)
    refine ⟨fun h ↦ ⟨fun C hC hxC ↦ ?_, fun C hC hxC ↦ ?_⟩, fun ⟨hU, hV⟩ C hC hxC ↦ ?_⟩
    · obtain ⟨w, hwC, hwU, _⟩ := h C hC hxC
      exact ⟨w, hwC, hwU⟩
    · obtain ⟨w, hwC, _, hwV⟩ := h C hC hxC
      exact ⟨w, hwC, hwV⟩
    · obtain ⟨u, huC, huU⟩ := hU C hC hxC
      obtain ⟨v, hvC, hvV⟩ := hV C hC hxC
      rcases hC.1.total huC hvC with huv | hvu
      · exact ⟨v, hvC, (OrderDual.ofDual U : UpperSet X).upper huv huU, hvV⟩
      · exact ⟨u, huC, huU, (OrderDual.ofDual V : UpperSet X).upper hvu hvV⟩
  idempotent' U := by
    change bethUpperSet (OrderDual.ofDual U) ≤ bethUpperSet (bethUpperSet (OrderDual.ofDual U))
    intro x hx C hC hxC
    obtain ⟨y, hyC, hy⟩ := hx C hC hxC
    exact hy C hC hyC
  le_apply' U := by
    change bethUpperSet (OrderDual.ofDual U) ≤ OrderDual.ofDual U
    intro x hx C _ hxC
    exact ⟨x, hxC, hx⟩

/-- Pointwise membership characterization for `bethNucleus X`: `x` belongs to `bethNucleus X U`
if and only if every Beth path through `x` intersects `U`. -/
@[grind =]
theorem mem_bethNucleus_iff {X : Type*} [PartialOrder X]
    (U : OrderDual (UpperSet X)) (x : X) :
    x ∈ (OrderDual.ofDual (bethNucleus X U) : UpperSet X) ↔
      ∀ C : Set X, IsBethPath X C → x ∈ C →
        (C ∩ ((OrderDual.ofDual U : UpperSet X) : Set X)).Nonempty :=
  Iff.rfl

private lemma isBethPath_of_maximal_isChain {X : Type*} [PartialOrder X] {M : Set X}
    (hM : Maximal (IsChain (· ≤ ·)) M) : IsBethPath X M := by
  refine ⟨hM.prop, fun u hu ↦ ?_⟩
  have hchain : IsChain (· ≤ ·) (insert u M) :=
    hM.prop.insert fun b hb _ ↦ Or.inr (hu hb)
  exact hM.mem_of_prop_insert hchain

/-- Zorn's lemma characterization of `bethNucleus X`: `x` belongs to `bethNucleus X U` if and
only if every maximal chain containing `x` intersects `U`. -/
theorem mem_bethNucleus_iff_maximalChain {X : Type*} [PartialOrder X]
    (U : OrderDual (UpperSet X)) (x : X) :
    x ∈ (OrderDual.ofDual (bethNucleus X U) : UpperSet X) ↔
      ∀ M : Set X, Maximal (IsChain (· ≤ ·)) M → x ∈ M →
        (M ∩ ((OrderDual.ofDual U : UpperSet X) : Set X)).Nonempty := by
  rw [mem_bethNucleus_iff]
  refine ⟨fun h M hM hxM ↦ h M (isBethPath_of_maximal_isChain hM) hxM, fun h C hC hxC ↦ ?_⟩
  obtain ⟨M, hmax, hCM⟩ := hC.1.exists_maxChain
  obtain ⟨y, hyM, hyU⟩ := h M (maximal_isChain_iff.mpr hmax) (hCM hxC)
  by_cases hyC : y ∈ C
  · exact ⟨y, hyC, hyU⟩
  · have hnotub : ¬ y ∈ upperBounds C := fun hub ↦ hyC (hC.2 hub)
    rw [mem_upperBounds] at hnotub
    push Not at hnotub
    obtain ⟨z, hzC, hnzy⟩ := hnotub
    have hyz : y ≤ z := (hmax.isChain.total (hCM hzC) hyM).resolve_left hnzy
    exact ⟨z, hzC, (OrderDual.ofDual U : UpperSet X).upper hyz hyU⟩

/-- The Beth nucleus `bethNucleus X` is dense (`bethNucleus X ⊥ = ⊥`). -/
theorem bethNucleus_bot (X : Type*) [PartialOrder X] :
    bethNucleus X ⊥ = ⊥ := by
  refine OrderDual.ofDual_inj.mp (UpperSet.ext (Set.ext fun x ↦ ?_))
  simp only [SetLike.mem_coe, mem_bethNucleus_iff, OrderDual.ofDual_bot, UpperSet.coe_top,
    Set.inter_empty, Set.not_nonempty_empty, Set.mem_empty_iff_false]
  obtain ⟨M, hmax, hxM⟩ := (Set.subsingleton_singleton (a := x)).isChain.exists_maxChain
  exact ⟨fun h ↦ h M (isBethPath_of_maximal_isChain (maximal_isChain_iff.mpr hmax)) (hxM rfl),
    False.elim⟩

/-- A Beth interpretation on a poset `X` is a nuclear interpretation for `bethNucleus X`. -/
abbrev BethInterpretation (X : Type*) [PartialOrder X] :=
  NuclearInterpretation (bethNucleus X)

/-- The standard Beth interpretation on a poset `X`. -/
@[expose] def standardBethInterpretation (X : Type*) [PartialOrder X] : BethInterpretation X :=
  standardNuclearInterpretation (bethNucleus X)

/-- Soundness of `standardBethInterpretation X` with respect to `IntProvable`. -/
theorem standardBethInterpretation_consistentWith_intProvable (P X : Type*) [PartialOrder X] :
    (standardBethInterpretation X).ConsistentWith (IntProvable (P := P)) :=
  standardNuclearInterpretation_consistentWith_intProvable P X (bethNucleus X)

end BethSemantics

/-! ### Example 2.5: Dragalin Semantics -/

section DragalinSemantics

/-- A Dragalin development frame on a poset `(X, ≤)`, associating to each world `x : X` a
collection `developments x` of nonempty subsets of `Set.Ici x` closed under upward restriction and
inner refinement. -/
@[ext]
structure DragalinFrame (X : Type*) [PartialOrder X] where
  /-- Collection of developments `D(x) ⊆ 𝒫(X)` at each stage `x : X`. -/
  developments : X → Set (Set X)
  /-- Every development `Z ∈ developments x` is nonempty. -/
  nonempty_of_mem : ∀ {x Z}, Z ∈ developments x → Z.Nonempty
  /-- Every development `Z ∈ developments x` is contained in `Set.Ici x`. -/
  subset_Ici_of_mem : ∀ {x Z}, Z ∈ developments x → Z ⊆ Set.Ici x
  /-- Upward restriction: if `x ≤ y` and `Z ∈ developments y`, some `Z' ∈ developments x`
  satisfies `Z' ⊆ Z`. -/
  exists_subset_of_le : ∀ {x y Z}, x ≤ y → Z ∈ developments y →
    ∃ Z' ∈ developments x, Z' ⊆ Z
  /-- Inner refinement: if `Z ∈ developments x` and `y ∈ Z`, some `Z' ∈ developments y` satisfies
  `Z' ⊆ Z`. -/
  exists_subset_of_mem : ∀ {x Z y}, Z ∈ developments x → y ∈ Z →
    ∃ Z' ∈ developments y, Z' ⊆ Z

/-- Upper set of worlds `x : X` whose every development in `D.developments x` intersects `U`. -/
@[expose] def dragalinUpperSet {X : Type*} [PartialOrder X] (D : DragalinFrame X)
    (U : UpperSet X) : UpperSet X where
  carrier := {x : X | ∀ Z ∈ D.developments x, (Z ∩ (U : Set X)).Nonempty}
  upper' x y hxy hx Z hZ := by
    obtain ⟨Z', hZ', hsub⟩ := D.exists_subset_of_le hxy hZ
    obtain ⟨w, hwZ', hwU⟩ := hx Z' hZ'
    exact ⟨w, hsub hwZ', hwU⟩

/-- The Dragalin nucleus `j_D` associated to a Dragalin frame `D` on `X`. -/
@[expose] def dragalinNucleus {X : Type*} [PartialOrder X] (D : DragalinFrame X) :
    Nucleus (OrderDual (UpperSet X)) where
  toFun U := OrderDual.toDual (dragalinUpperSet D (OrderDual.ofDual U))
  map_inf' U V := by
    apply OrderDual.ofDual_inj.mp
    ext x
    change (∀ Z ∈ D.developments x,
        (Z ∩ (((OrderDual.ofDual U : UpperSet X) : Set X) ∩
          ((OrderDual.ofDual V : UpperSet X) : Set X))).Nonempty) ↔
      (∀ Z ∈ D.developments x,
          (Z ∩ ((OrderDual.ofDual U : UpperSet X) : Set X)).Nonempty) ∧
        (∀ Z ∈ D.developments x,
          (Z ∩ ((OrderDual.ofDual V : UpperSet X) : Set X)).Nonempty)
    refine ⟨fun h ↦ ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩, fun ⟨hU, hV⟩ Z hZ ↦ ?_⟩
    · obtain ⟨w, hwZ, hwU, _⟩ := h Z hZ
      exact ⟨w, hwZ, hwU⟩
    · obtain ⟨w, hwZ, _, hwV⟩ := h Z hZ
      exact ⟨w, hwZ, hwV⟩
    · obtain ⟨y, hyZ, hyU⟩ := hU Z hZ
      obtain ⟨Z', hZ', hsub⟩ := D.exists_subset_of_mem hZ hyZ
      have hyx : x ≤ y := D.subset_Ici_of_mem hZ hyZ
      have hyV : y ∈ dragalinUpperSet D (OrderDual.ofDual V) :=
        (dragalinUpperSet D (OrderDual.ofDual V)).upper hyx hV
      obtain ⟨z, hzZ', hzV⟩ := hyV Z' hZ'
      have hyz : y ≤ z := D.subset_Ici_of_mem hZ' hzZ'
      exact ⟨z, hsub hzZ', (OrderDual.ofDual U : UpperSet X).upper hyz hyU, hzV⟩
  idempotent' U := by
    change dragalinUpperSet D (OrderDual.ofDual U) ≤
      dragalinUpperSet D (dragalinUpperSet D (OrderDual.ofDual U))
    intro x hx Z hZ
    obtain ⟨y, hyZ, hy⟩ := hx Z hZ
    obtain ⟨Z', hZ', hsub⟩ := D.exists_subset_of_mem hZ hyZ
    obtain ⟨z, hzZ', hzU⟩ := hy Z' hZ'
    exact ⟨z, hsub hzZ', hzU⟩
  le_apply' U := by
    change dragalinUpperSet D (OrderDual.ofDual U) ≤ OrderDual.ofDual U
    intro x hx Z hZ
    obtain ⟨y, hyZ⟩ := D.nonempty_of_mem hZ
    exact ⟨y, hyZ, (OrderDual.ofDual U : UpperSet X).upper (D.subset_Ici_of_mem hZ hyZ) hx⟩

/-- Pointwise membership characterization for `dragalinNucleus D`: `x` belongs to
`dragalinNucleus D U` if and only if every development in `D.developments x` intersects `U`. -/
@[grind =]
theorem mem_dragalinNucleus_iff {X : Type*} [PartialOrder X] (D : DragalinFrame X)
    (U : OrderDual (UpperSet X)) (x : X) :
    x ∈ (OrderDual.ofDual (dragalinNucleus D U) : UpperSet X) ↔
      ∀ Z ∈ D.developments x, (Z ∩ ((OrderDual.ofDual U : UpperSet X) : Set X)).Nonempty :=
  by rfl

/-- A Dragalin interpretation on `(X, D)` is a nuclear interpretation for `dragalinNucleus D`. -/
abbrev DragalinInterpretation {X : Type*} [PartialOrder X] (D : DragalinFrame X) :=
  NuclearInterpretation (dragalinNucleus D)

/-- The standard Dragalin interpretation on `(X, D)`. -/
@[expose] def standardDragalinInterpretation {X : Type*} [PartialOrder X] (D : DragalinFrame X) :
    DragalinInterpretation D :=
  standardNuclearInterpretation (dragalinNucleus D)

/-- Soundness of `standardDragalinInterpretation D` with respect to `IntProvable`. -/
theorem standardDragalinInterpretation_consistentWith_intProvable (P X : Type*)
    [PartialOrder X] (D : DragalinFrame X) :
    (standardDragalinInterpretation D).ConsistentWith (IntProvable (P := P)) :=
  standardNuclearInterpretation_consistentWith_intProvable P X (dragalinNucleus D)

/-- The canonical Dragalin frame realizing Kripke semantics on a poset `X`, with
`developments x = {{y} | y ≥ x}`. -/
@[expose] def kripkeDragalinFrame (X : Type*) [PartialOrder X] : DragalinFrame X where
  developments x := {Z | ∃ y ≥ x, Z = {y}}
  nonempty_of_mem := by rintro x Z ⟨y, _, rfl⟩; exact Set.singleton_nonempty y
  subset_Ici_of_mem := by rintro x Z ⟨y, hy, rfl⟩; exact Set.singleton_subset_iff.mpr hy
  exists_subset_of_le := by
    rintro x y Z hxy ⟨w, hyw, rfl⟩
    exact ⟨{w}, ⟨w, hxy.trans hyw, rfl⟩, Set.Subset.rfl⟩
  exists_subset_of_mem := by
    rintro x Z y ⟨w, _, rfl⟩ hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨{y}, ⟨y, le_rfl, rfl⟩, Set.Subset.rfl⟩

/-- The Dragalin nucleus of `kripkeDragalinFrame X` coincides with `kripkeNucleus X`. -/
theorem dragalinNucleus_kripkeDragalinFrame (X : Type*) [PartialOrder X] :
    dragalinNucleus (kripkeDragalinFrame X) = kripkeNucleus X := by
  refine Nucleus.ext fun U ↦ OrderDual.ofDual_inj.mp (UpperSet.ext (Set.ext fun x ↦ ?_))
  simp only [SetLike.mem_coe, kripkeNucleus_apply, mem_dragalinNucleus_iff]
  refine ⟨fun h ↦ ?_, fun hx Z ⟨y, hxy, hZ⟩ ↦ ?_⟩
  · obtain ⟨w, hw1, hw2⟩ := h {x} ⟨x, le_rfl, rfl⟩
    rw [Set.mem_singleton_iff] at hw1
    exact hw1 ▸ hw2
  · subst hZ
    exact ⟨y, Set.mem_singleton y, (OrderDual.ofDual U : UpperSet X).upper hxy hx⟩

/-- The canonical Dragalin frame realizing Beth semantics on a poset `X`, with
`developments x = {C ∩ Set.Ici y | y ≥ x, IsBethPath X C, y ∈ C}`. -/
@[expose] def bethDragalinFrame (X : Type*) [PartialOrder X] : DragalinFrame X where
  developments x := {Z | ∃ y ≥ x, ∃ C, IsBethPath X C ∧ y ∈ C ∧ Z = C ∩ Set.Ici y}
  nonempty_of_mem := by rintro x Z ⟨y, _, C, _, hyC, rfl⟩; exact ⟨y, hyC, le_rfl⟩
  subset_Ici_of_mem := by
    rintro x Z ⟨y, hxy, C, _, _, rfl⟩ z ⟨_, hyz⟩
    exact hxy.trans hyz
  exists_subset_of_le := by
    rintro x y Z hxy ⟨w, hyw, C, hC, hwC, rfl⟩
    exact ⟨C ∩ Set.Ici w, ⟨w, hxy.trans hyw, C, hC, hwC, rfl⟩, Set.Subset.rfl⟩
  exists_subset_of_mem := by
    rintro x Z y ⟨w, _, C, hC, hwC, rfl⟩ ⟨hyC, hwy⟩
    exact ⟨C ∩ Set.Ici y, ⟨y, le_rfl, C, hC, hyC, rfl⟩,
      Set.inter_subset_inter_right C (Set.Ici_subset_Ici.mpr hwy)⟩

/-- The Dragalin nucleus of `bethDragalinFrame X` coincides with `bethNucleus X`. -/
theorem dragalinNucleus_bethDragalinFrame (X : Type*) [PartialOrder X] :
    dragalinNucleus (bethDragalinFrame X) = bethNucleus X := by
  refine Nucleus.ext fun U ↦ OrderDual.ofDual_inj.mp (UpperSet.ext (Set.ext fun x ↦ ?_))
  simp only [SetLike.mem_coe, mem_dragalinNucleus_iff, mem_bethNucleus_iff]
  refine ⟨fun h C hC hxC ↦ ?_, fun h Z ⟨y, hxy, C, hC, hyC, hZ⟩ ↦ ?_⟩
  · obtain ⟨w, ⟨hwC, _⟩, hwU⟩ := h (C ∩ Set.Ici x) ⟨x, le_rfl, C, hC, hxC, rfl⟩
    exact ⟨w, hwC, hwU⟩
  · subst hZ
    obtain ⟨w, hwC', hwU⟩ := h (insert x (C ∩ Set.Ici y))
      (isBethPath_insert_inter_Ici hC hxy hyC) (Set.mem_insert _ _)
    rcases Set.mem_insert_iff.mp hwC' with rfl | hw
    · exact ⟨y, ⟨hyC, le_rfl⟩, (OrderDual.ofDual U : UpperSet X).upper hxy hwU⟩
    · exact ⟨w, hw, hwU⟩

/-! ### Nontrivial Separation Witness on the Three-Element Fork Poset -/

/-- The upper set `{left, right}` of maximal leaves in `Order.ForkPoset`. -/
@[expose] def forkLeavesUpperSet : UpperSet Order.ForkPoset where
  carrier := {Order.ForkPoset.left, Order.ForkPoset.right}
  upper' x y hxy hx := by
    rcases hx with rfl | rfl
    · induction y using WithBot.recBotCoe with
      | bot =>
        exact (Order.ForkPoset.not_left_le_right
          (hxy.trans (Order.ForkPoset.root_le Order.ForkPoset.right))).elim
      | coe a =>
        rcases a with ⟨b, ⟨⟩⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
    · induction y using WithBot.recBotCoe with
      | bot =>
        exact (Order.ForkPoset.not_right_le_left
          (hxy.trans (Order.ForkPoset.root_le Order.ForkPoset.left))).elim
      | coe a =>
        rcases a with ⟨b, ⟨⟩⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl

/-- On the non-linear three-element fork poset `Order.ForkPoset`, the root belongs to
`bethNucleus Order.ForkPoset {left, right}` while `root ∉ {left, right}`. -/
theorem forkPoset_root_mem_bethNucleus_leaves :
    Order.ForkPoset.root ∈
        (OrderDual.ofDual
          (bethNucleus Order.ForkPoset (OrderDual.toDual forkLeavesUpperSet)) :
          UpperSet Order.ForkPoset) ∧
      Order.ForkPoset.root ∉ forkLeavesUpperSet := by
  refine ⟨?_, ?_⟩
  · rw [mem_bethNucleus_iff, OrderDual.ofDual_toDual]
    intro C hC _
    by_cases hl : Order.ForkPoset.left ∈ C
    · exact ⟨Order.ForkPoset.left, hl, Or.inl rfl⟩
    · by_cases hr : Order.ForkPoset.right ∈ C
      · exact ⟨Order.ForkPoset.right, hr, Or.inr rfl⟩
      · have hsub : Order.ForkPoset.left ∈ upperBounds C := by
          intro c hc
          induction c using WithBot.recBotCoe with
          | bot => exact Order.ForkPoset.root_le Order.ForkPoset.left
          | coe a =>
            rcases a with ⟨b, ⟨⟩⟩
            cases b
            · exact (hl hc).elim
            · exact (hr hc).elim
        exact ⟨Order.ForkPoset.left, hC.2 hsub, Or.inl rfl⟩
  · rintro (h | h)
    · exact WithBot.bot_ne_coe h
    · exact WithBot.bot_ne_coe h

/-- On `Order.ForkPoset`, the Beth nucleus is strictly larger than the Kripke nucleus (`⊥`). -/
theorem kripkeNucleus_lt_bethNucleus_forkPoset :
    kripkeNucleus Order.ForkPoset < bethNucleus Order.ForkPoset := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem := forkPoset_root_mem_bethNucleus_leaves.1
  rw [← h, kripkeNucleus_apply, OrderDual.ofDual_toDual] at hmem
  exact forkPoset_root_mem_bethNucleus_leaves.2 hmem

/-- On `Order.ForkPoset`, `bethNucleus Order.ForkPoset ≠ ⊥`. -/
theorem bethNucleus_forkPoset_ne_bot :
    bethNucleus Order.ForkPoset ≠ ⊥ :=
  kripkeNucleus_lt_bethNucleus_forkPoset.ne'

/-- On `Order.ForkPoset`, `bethNucleus Order.ForkPoset ≠ ⊤` (since `bethNucleus` is dense). -/
theorem bethNucleus_forkPoset_ne_top :
    bethNucleus Order.ForkPoset ≠ ⊤ := by
  intro h
  have hbot : bethNucleus Order.ForkPoset ⊥ = ⊤ := by rw [h, Nucleus.top_apply]
  rw [bethNucleus_bot] at hbot
  have hroot : Order.ForkPoset.root ∈ (OrderDual.ofDual (⊤ : OrderDual (UpperSet Order.ForkPoset)) :
      UpperSet Order.ForkPoset) := by
    rw [OrderDual.ofDual_top]
    exact UpperSet.mem_bot
  rw [← hbot, OrderDual.ofDual_bot] at hroot
  exact UpperSet.notMem_top hroot

end DragalinSemantics

end Papers.arxiv_2207_14705
