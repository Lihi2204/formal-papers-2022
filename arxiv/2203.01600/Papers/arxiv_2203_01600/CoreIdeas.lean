module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01600.Defs

import Mathlib.Data.Multiset.AddSub

/-!
# The Core Ideas: Right-Compatibility and Left-Compatibility (Section 4)

This module formalizes items 4 and 5 (right-compatibility and left-compatibility) and the
Example of Section 4 (lines 1146–1164) of Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`):

* `Papers.arxiv_2203_01600.RuleInstance`: a generic sequent-calculus rule instance given by its
  list of premise sequents and its conclusion sequent, together with context-appending
  `RuleInstance.appendContext`.
* `Papers.arxiv_2203_01600.IsRightCompatible`: abstract formulation of right-compatibility
  (Section 4, item 4, lines 1148–1149).
* `Papers.arxiv_2203_01600.IsLeftCompatible`: dualized formulation of left-compatibility
  (Section 4, item 5, line 1150, swapping antecedent/succedent in the non-empty-context guard).
* `Papers.arxiv_2203_01600.BiInt.NonInitRuleInstance`: the non-initial rule instances of `BiInt`
  with their explicit antecedent and succedent contexts.
* **Section 4 Example**: `BiInt.imp_rightCompatible` (`⊃` is right-compatible in `BiInt`),
  `BiInt.not_coimp_literalLeftCompatible` (counterexample showing that substituting only "left rule"
  for "right rule" in item 4 without dualizing the side-condition order fails for `≺`), and
  `BiInt.coimp_leftCompatible` (`≺` satisfies the dualized left-compatibility `IsLeftCompatible`).
-/

public section

namespace Papers.arxiv_2203_01600

universe u

/-- A generic sequent-calculus rule instance over a formula type `Form`, specified by its list of
premise sequents `(Γ_i, Δ_i)` and conclusion sequent `(Γ, Δ)`. -/
@[ext]
structure RuleInstance (Form : Type u) : Type u where
  /-- The list of premise sequents `(antecedent, succedent)`. -/
  premises : List (Multiset Form × Multiset Form)
  /-- The conclusion sequent `(antecedent, succedent)`. -/
  conclusion : Multiset Form × Multiset Form

namespace RuleInstance

variable {Form : Type u}

/-- Append multiset `X` to every antecedent and multiset `Y` to every succedent in a rule
instance (both premises and conclusion). -/
@[expose]
def appendContext (r : RuleInstance Form) (X Y : Multiset Form) : RuleInstance Form where
  premises := r.premises.map (fun s ↦ (s.1 + X, s.2 + Y))
  conclusion := (r.conclusion.1 + X, r.conclusion.2 + Y)

/-- Premises of `r.appendContext X Y`. -/
@[simp]
theorem appendContext_premises (r : RuleInstance Form) (X Y : Multiset Form) :
    (r.appendContext X Y).premises = r.premises.map (fun s ↦ (s.1 + X, s.2 + Y)) := rfl

/-- Conclusion of `r.appendContext X Y`. -/
@[simp]
theorem appendContext_conclusion (r : RuleInstance Form) (X Y : Multiset Form) :
    (r.appendContext X Y).conclusion = (r.conclusion.1 + X, r.conclusion.2 + Y) := rfl

end RuleInstance

/-- Abstract right-compatibility property from Section 4 (item 4, lines 1148–1149):
for any multisets `(X, Y)` permitted as `(antecedent, succedent)` context of the right rule:
1. appending `(X, Y)` to `(antecedent, succedent)` everywhere in any non-initial rule instance with
   non-empty antecedent context yields a valid rule instance; and
2. appending `(Y, X)` to `(antecedent, succedent)` — i.e. `(X, Y)` to `(succedent, antecedent)` —
   everywhere in any non-initial rule instance with non-empty succedent context yields a valid rule
   instance. -/
def IsRightCompatible {Form : Type u} {R : Type u}
    (Permitted : Multiset Form → Multiset Form → Prop)
    (HasNonEmptyAntCtx HasNonEmptySucCtx : R → Prop)
    (toRule : R → RuleInstance Form)
    (IsValid : RuleInstance Form → Prop) : Prop :=
  ∀ X Y : Multiset Form, Permitted X Y →
    (∀ r : R, HasNonEmptyAntCtx r → IsValid ((toRule r).appendContext X Y)) ∧
    (∀ r : R, HasNonEmptySucCtx r → IsValid ((toRule r).appendContext Y X))

/-- Dualized left-compatibility property for Section 4 (item 5, line 1150):
for any multisets `(X, Y)` permitted as `(antecedent, succedent)` context of the left rule:
1. appending `(X, Y)` to `(antecedent, succedent)` everywhere in any non-initial rule instance with
   non-empty succedent context yields a valid rule instance; and
2. appending `(Y, X)` to `(antecedent, succedent)` — i.e. `(X, Y)` to `(succedent, antecedent)` —
   everywhere in any non-initial rule instance with non-empty antecedent context yields a valid rule
   instance. -/
def IsLeftCompatible {Form : Type u} {R : Type u}
    (Permitted : Multiset Form → Multiset Form → Prop)
    (HasNonEmptyAntCtx HasNonEmptySucCtx : R → Prop)
    (toRule : R → RuleInstance Form)
    (IsValid : RuleInstance Form → Prop) : Prop :=
  ∀ X Y : Multiset Form, Permitted X Y →
    (∀ r : R, HasNonEmptySucCtx r → IsValid ((toRule r).appendContext X Y)) ∧
    (∀ r : R, HasNonEmptyAntCtx r → IsValid ((toRule r).appendContext Y X))

/-- Unfolding characterization of `IsRightCompatible`. -/
theorem isRightCompatible_iff {Form : Type u} {R : Type u}
    {Permitted : Multiset Form → Multiset Form → Prop}
    {HasNonEmptyAntCtx HasNonEmptySucCtx : R → Prop}
    {toRule : R → RuleInstance Form}
    {IsValid : RuleInstance Form → Prop} :
    IsRightCompatible Permitted HasNonEmptyAntCtx HasNonEmptySucCtx toRule IsValid ↔
      ∀ X Y : Multiset Form, Permitted X Y →
        (∀ r : R, HasNonEmptyAntCtx r → IsValid ((toRule r).appendContext X Y)) ∧
        (∀ r : R, HasNonEmptySucCtx r → IsValid ((toRule r).appendContext Y X)) := Iff.rfl

/-- Unfolding characterization of `IsLeftCompatible`. -/
theorem isLeftCompatible_iff {Form : Type u} {R : Type u}
    {Permitted : Multiset Form → Multiset Form → Prop}
    {HasNonEmptyAntCtx HasNonEmptySucCtx : R → Prop}
    {toRule : R → RuleInstance Form}
    {IsValid : RuleInstance Form → Prop} :
    IsLeftCompatible Permitted HasNonEmptyAntCtx HasNonEmptySucCtx toRule IsValid ↔
      ∀ X Y : Multiset Form, Permitted X Y →
        (∀ r : R, HasNonEmptySucCtx r → IsValid ((toRule r).appendContext X Y)) ∧
        (∀ r : R, HasNonEmptyAntCtx r → IsValid ((toRule r).appendContext Y X)) := Iff.rfl

namespace BiInt

variable {α : Type u}

/-- All non-initial rule instances of `BiInt` (Figure 1, excluding `init`, `⊤_R`, `⊥_L`). -/
inductive NonInitRuleInstance (α : Type u) : Type u
  /-- Instance of `cut`. -/
  | cut (Γ Δ : Multiset (Formula α)) (A : Formula α)
  /-- Instance of weakening `w`. -/
  | w (Γ Δ Φ Ψ : Multiset (Formula α))
  /-- Instance of contraction `contr`. -/
  | contr (Γ Φ Δ Ψ : Multiset (Formula α))
  /-- Instance of `∧_L`. -/
  | andL (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `∧_R`. -/
  | andR (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `∨_L`. -/
  | orL (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `∨_R`. -/
  | orR (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `⊃_L`. -/
  | impL (Γ Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `⊃_R` (empty succedent context). -/
  | impR (Γ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `≺_L` (empty antecedent context). -/
  | coimpL (Δ : Multiset (Formula α)) (A B : Formula α)
  /-- Instance of `≺_R`. -/
  | coimpR (Γ Δ : Multiset (Formula α)) (A B : Formula α)

namespace NonInitRuleInstance

/-- The antecedent context of a non-initial `BiInt` rule instance. Notice `coimpL` has empty
antecedent context `0`. -/
@[expose]
def antContext : NonInitRuleInstance α → Multiset (Formula α)
  | .cut Γ _ _ => Γ
  | .w Γ _ _ _ => Γ
  | .contr Γ _ _ _ => Γ
  | .andL Γ _ _ _ => Γ
  | .andR Γ _ _ _ => Γ
  | .orL Γ _ _ _ => Γ
  | .orR Γ _ _ _ => Γ
  | .impL Γ _ _ _ => Γ
  | .impR Γ _ _ => Γ
  | .coimpL _ _ _ => 0
  | .coimpR Γ _ _ _ => Γ

/-- The succedent context of a non-initial `BiInt` rule instance. Notice `impR` has empty
succedent context `0`. -/
@[expose]
def sucContext : NonInitRuleInstance α → Multiset (Formula α)
  | .cut _ Δ _ => Δ
  | .w _ Δ _ _ => Δ
  | .contr _ _ _ Ψ => Ψ
  | .andL _ Δ _ _ => Δ
  | .andR _ Δ _ _ => Δ
  | .orL _ Δ _ _ => Δ
  | .orR _ Δ _ _ => Δ
  | .impL _ Δ _ _ => Δ
  | .impR _ _ _ => 0
  | .coimpL Δ _ _ => Δ
  | .coimpR _ Δ _ _ => Δ

/-- Convert a `BiInt` non-initial rule instance into its `(premises, conclusion)` sequent rule. -/
def toRuleInstance : NonInitRuleInstance α → RuleInstance (Formula α)
  | .cut Γ Δ A => ⟨[(Γ, A ::ₘ Δ), (A ::ₘ Γ, Δ)], (Γ, Δ)⟩
  | .w Γ Δ Φ Ψ => ⟨[(Γ, Δ)], (Γ + Φ, Δ + Ψ)⟩
  | .contr Γ Φ Δ Ψ => ⟨[(Γ + Φ + Φ, Δ + Δ + Ψ)], (Γ + Φ, Δ + Ψ)⟩
  | .andL Γ Δ A B => ⟨[(A ::ₘ B ::ₘ Γ, Δ)], (.and A B ::ₘ Γ, Δ)⟩
  | .andR Γ Δ A B => ⟨[(Γ, A ::ₘ Δ), (Γ, B ::ₘ Δ)], (Γ, .and A B ::ₘ Δ)⟩
  | .orL Γ Δ A B => ⟨[(A ::ₘ Γ, Δ), (B ::ₘ Γ, Δ)], (.or A B ::ₘ Γ, Δ)⟩
  | .orR Γ Δ A B => ⟨[(Γ, A ::ₘ B ::ₘ Δ)], (Γ, .or A B ::ₘ Δ)⟩
  | .impL Γ Δ A B => ⟨[(Γ, A ::ₘ Δ), (B ::ₘ Γ, Δ)], (.imp A B ::ₘ Γ, Δ)⟩
  | .impR Γ A B => ⟨[(A ::ₘ Γ, {B})], (Γ, {.imp A B})⟩
  | .coimpL Δ A B => ⟨[({A}, B ::ₘ Δ)], ({.coimp A B}, Δ)⟩
  | .coimpR Γ Δ A B => ⟨[(Γ, A ::ₘ Δ), (B ::ₘ Γ, Δ)], (Γ, .coimp A B ::ₘ Δ)⟩

end NonInitRuleInstance

/-- A `RuleInstance` is a valid non-initial rule instance of `BiInt` if it arises from one of the
non-initial rule schemas of `BiInt`. -/
def IsValidNonInitRule (ri : RuleInstance (Formula α)) : Prop :=
  ∃ r : NonInitRuleInstance α, r.toRuleInstance = ri

/-- Context multisets `(X, Y)` permitted in the right rule `⊃_R` of `BiInt`: `X` is arbitrary and
`Y` must be empty. -/
def PermittedImpRCtx (_X Y : Multiset (Formula α)) : Prop :=
  Y = 0

/-- Context multisets `(X, Y)` permitted in the left rule `≺_L` of `BiInt`: `X` must be empty and
`Y` is arbitrary. -/
def PermittedCoimpLCtx (X _Y : Multiset (Formula α)) : Prop :=
  X = 0

private theorem appendAnt_valid (X : Multiset (Formula α)) (r : NonInitRuleInstance α)
    (h : r.antContext ≠ 0) :
    IsValidNonInitRule ((r.toRuleInstance).appendContext X 0) := by
  cases r with
  | cut Γ Δ A =>
    refine ⟨.cut (Γ + X) Δ A, ?_⟩
    ext <;> simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | w Γ Δ Φ Ψ =>
    refine ⟨.w (Γ + X) Δ Φ Ψ, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
    congr 2; rw [Multiset.add_assoc, Multiset.add_comm X Φ, ← Multiset.add_assoc]
  | contr Γ Φ Δ Ψ =>
    refine ⟨.contr (Γ + X) Φ Δ Ψ, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
    congr 1
    · simp only [List.cons.injEq, Prod.mk.injEq, and_true]
      rw [Multiset.add_assoc (Γ + X) Φ Φ, Multiset.add_assoc Γ X (Φ + Φ),
        Multiset.add_comm X (Φ + Φ), ← Multiset.add_assoc Γ (Φ + Φ) X,
        ← Multiset.add_assoc Γ Φ Φ]
    · simp only [Prod.mk.injEq, and_true]
      rw [Multiset.add_assoc, Multiset.add_comm X Φ, ← Multiset.add_assoc]
  | andL Γ Δ A B =>
    refine ⟨.andL (Γ + X) Δ A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | andR Γ Δ A B =>
    refine ⟨.andR (Γ + X) Δ A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
  | orL Γ Δ A B =>
    refine ⟨.orL (Γ + X) Δ A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | orR Γ Δ A B =>
    refine ⟨.orR (Γ + X) Δ A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
  | impL Γ Δ A B =>
    refine ⟨.impL (Γ + X) Δ A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | impR Γ A B =>
    refine ⟨.impR (Γ + X) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | coimpL Δ A B =>
    exact (h rfl).elim
  | coimpR Γ Δ A B =>
    refine ⟨.coimpR (Γ + X) Δ A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]

private theorem appendSuc_valid (Y : Multiset (Formula α)) (r : NonInitRuleInstance α)
    (h : r.sucContext ≠ 0) :
    IsValidNonInitRule ((r.toRuleInstance).appendContext 0 Y) := by
  cases r with
  | cut Γ Δ A =>
    refine ⟨.cut Γ (Δ + Y) A, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | w Γ Δ Φ Ψ =>
    refine ⟨.w Γ (Δ + Y) Φ Ψ, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
    congr 2; rw [Multiset.add_assoc, Multiset.add_comm Y Ψ, ← Multiset.add_assoc]
  | contr Γ Φ Δ Ψ =>
    refine ⟨.contr Γ Φ Δ (Ψ + Y), ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.add_assoc]
  | andL Γ Δ A B =>
    refine ⟨.andL Γ (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
  | andR Γ Δ A B =>
    refine ⟨.andR Γ (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | orL Γ Δ A B =>
    refine ⟨.orL Γ (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero]
  | orR Γ Δ A B =>
    refine ⟨.orR Γ (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | impL Γ Δ A B =>
    refine ⟨.impL Γ (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | impR Γ A B =>
    exact (h rfl).elim
  | coimpL Δ A B =>
    refine ⟨.coimpL (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]
  | coimpR Γ Δ A B =>
    refine ⟨.coimpR Γ (Δ + Y) A B, ?_⟩
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.cons_add]

/-- **Section 4 Example (lines 1156–1160)**: `⊃` is right-compatible in `BiInt`. -/
theorem imp_rightCompatible :
    IsRightCompatible (Form := Formula α) (R := NonInitRuleInstance α)
      PermittedImpRCtx
      (fun r ↦ r.antContext ≠ 0) (fun r ↦ r.sucContext ≠ 0)
      NonInitRuleInstance.toRuleInstance IsValidNonInitRule := by
  intro X Y hY
  change Y = 0 at hY
  subst hY
  exact ⟨fun r hr ↦ appendAnt_valid X r hr, fun r hr ↦ appendSuc_valid X r hr⟩

/-- Counterexample showing that the literal wording of Section 4, item 5 (`main.tex:1150`,
replacing only "right rule" by "left rule" in item 4 without dualizing the non-empty-context side
condition) fails for `≺` (`main.tex:1161`): appending `(0, {⊤})` to the `⊃_R` instance
`⊤, ⊤ ⇒ ⊤ / ⊤ ⇒ ⊤ ⊃ ⊤` (which has non-empty antecedent context `{⊤}`) produces an invalid rule
instance. -/
theorem not_coimp_literalLeftCompatible :
    ¬ IsRightCompatible (Form := Formula α) (R := NonInitRuleInstance α)
      PermittedCoimpLCtx
      (fun r ↦ r.antContext ≠ 0) (fun r ↦ r.sucContext ≠ 0)
      NonInitRuleInstance.toRuleInstance IsValidNonInitRule := by
  intro hcompat
  have hvalid := (hcompat 0 {.top} rfl).1 (.impR {.top} .top .top) (by
    intro h0
    exact Multiset.singleton_ne_zero Formula.top h0)
  rcases hvalid with ⟨r, hr⟩
  have hprem :
      r.toRuleInstance.premises =
        [(Formula.top ::ₘ {Formula.top}, Formula.top ::ₘ {Formula.top})] := by
    rw [hr]
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      List.map_cons, List.map_nil, Multiset.add_zero, Multiset.singleton_add]
  have hconc :
      r.toRuleInstance.conclusion =
        ({Formula.top}, Formula.imp .top .top ::ₘ {Formula.top}) := by
    rw [hr]
    simp only [NonInitRuleInstance.toRuleInstance, RuleInstance.appendContext,
      Multiset.add_zero, Multiset.singleton_add]
  cases r with
  | cut _ _ _ | andR _ _ _ _ | orL _ _ _ _ | impL _ _ _ _ | coimpR _ _ _ _ =>
    simp only [NonInitRuleInstance.toRuleInstance, List.cons.injEq, List.cons_ne_nil,
      and_false] at hprem
  | w Γ Δ Φ Ψ =>
    simp only [NonInitRuleInstance.toRuleInstance, List.cons.injEq, Prod.mk.injEq,
      and_true] at hprem
    simp only [NonInitRuleInstance.toRuleInstance, Prod.mk.injEq] at hconc
    have hcard := congrArg Multiset.card hconc.1
    rw [Multiset.card_add, hprem.1] at hcard
    simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
    omega
  | contr Γ Φ Δ Ψ =>
    simp only [NonInitRuleInstance.toRuleInstance, List.cons.injEq, Prod.mk.injEq,
      and_true] at hprem
    simp only [NonInitRuleInstance.toRuleInstance, Prod.mk.injEq] at hconc
    have hmem : Formula.imp .top .top ∈ Δ + Ψ := by
      rw [hconc.2]; exact Multiset.mem_cons_self _ _
    have hmem' : Formula.imp .top .top ∈ Δ + Δ + Ψ := by
      rcases Multiset.mem_add.mp hmem with hΔ | hΨ
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hΔ)))
      · exact Multiset.mem_add.mpr (Or.inr hΨ)
    rw [hprem.2] at hmem'
    simp only [Multiset.mem_cons, Multiset.mem_singleton, reduceCtorEq, or_self] at hmem'
  | andL Γ Δ A B =>
    simp only [NonInitRuleInstance.toRuleInstance, Prod.mk.injEq] at hconc
    have hmem : Formula.and A B ∈ ({Formula.top} : Multiset (Formula α)) := by
      rw [← hconc.1]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_singleton, reduceCtorEq] at hmem
  | orR Γ Δ A B =>
    simp only [NonInitRuleInstance.toRuleInstance, Prod.mk.injEq] at hconc
    have hmem : Formula.or A B ∈
        (Formula.imp .top .top ::ₘ ({Formula.top} : Multiset (Formula α))) := by
      rw [← hconc.2]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.mem_singleton, reduceCtorEq, or_self] at hmem
  | impR Γ A B =>
    simp only [NonInitRuleInstance.toRuleInstance, Prod.mk.injEq] at hconc
    have hcard := congrArg Multiset.card hconc.2
    simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
    omega
  | coimpL Δ A B =>
    simp only [NonInitRuleInstance.toRuleInstance, Prod.mk.injEq] at hconc
    have hmem : Formula.coimp A B ∈ ({Formula.top} : Multiset (Formula α)) := by
      rw [← hconc.1]; exact Multiset.mem_singleton_self _
    simp only [Multiset.mem_singleton, reduceCtorEq] at hmem

/-- **Section 4 Example (line 1161, dualized item 5)**: `≺` is left-compatible in `BiInt`. -/
theorem coimp_leftCompatible :
    IsLeftCompatible (Form := Formula α) (R := NonInitRuleInstance α)
      PermittedCoimpLCtx
      (fun r ↦ r.antContext ≠ 0) (fun r ↦ r.sucContext ≠ 0)
      NonInitRuleInstance.toRuleInstance IsValidNonInitRule := by
  intro X Y hX
  change X = 0 at hX
  subst hX
  exact ⟨fun r hr ↦ appendSuc_valid Y r hr, fun r hr ↦ appendAnt_valid Y r hr⟩

end BiInt

end Papers.arxiv_2203_01600
