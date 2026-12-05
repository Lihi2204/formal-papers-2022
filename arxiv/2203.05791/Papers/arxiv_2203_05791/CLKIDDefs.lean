module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05791.ProofSystem

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Definitions for Cyclic Proof Systems `CLKID` and `CLKID^ω_a`

This file formalizes the full first-order syntax, inference rules, derivation trees, traces,
global trace condition, tree-unfolding, cyclic pre-proofs, cyclic proofs, and (cut-free)
provability predicates for Brotherston and Simpson's cyclic proof system `CLKID` (with standard
left equality rule `(=L)`) and its equality-retaining variant `CLKID^ω_a` (`\CLKIDa`, with
`(=L')`). All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.05791».CLKIDFormula`: full first-order formulas over an inductive signature,
  with free variables `CLKIDFormula.freeVars`, inductive predicate test `CLKIDFormula.isIndPred`,
  and capture-avoiding simultaneous substitution `CLKIDFormula.subst`.
- `Papers.«arxiv-2203.05791».EqRuleMode`, `Papers.«arxiv-2203.05791».CLKIDRuleApp`,
  `Papers.«arxiv-2203.05791».CLKIDRuleInstance`: full inference rules of `CLKID` and
  `CLKID^ω_a`.
- `Papers.«arxiv-2203.05791».CLKIDDerivationTree`, `Papers.«arxiv-2203.05791».CLKIDInfPath`,
  `Papers.«arxiv-2203.05791».CLKIDTraceStep`, `Papers.«arxiv-2203.05791».CLKIDSatisfiesGTC`:
  derivation trees, infinite paths, traces, progress points, and the global trace condition.
- `Papers.«arxiv-2203.05791».CLKIDPreProof`, `Papers.«arxiv-2203.05791».CLKIDProof`,
  `Papers.«arxiv-2203.05791».ProvableCLKID`, `Papers.«arxiv-2203.05791».CutFreeProvableCLKID`,
  `Papers.«arxiv-2203.05791».ProvableCLKIDa`, `Papers.«arxiv-2203.05791».CutFreeProvableCLKIDa`:
  cyclic pre-proofs, tree-unfolding, proofs, and (cut-free) provability in `CLKID` and
  `CLKID^ω_a`.

## Source correspondence

- `fig_rules.tex`, `proof-system.tex`,
  `unary_counter_example.tex` (§3, §4.3), `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-! ### Fresh Variable Utilities -/

private theorem exists_gt_of_finite {s : Set ℕ} (hs : s.Finite) :
    ∃ N : ℕ, ∀ v ∈ s, v < N := by
  refine Set.Finite.induction_on (motive := fun t _ ↦ ∃ N : ℕ, ∀ v ∈ t, v < N) s hs
    ⟨0, fun _ h ↦ False.elim h⟩ fun {a t} _ _ ⟨N, hN⟩ ↦ ?_
  refine ⟨max (a + 1) N, fun v hv ↦ ?_⟩
  rcases hv with rfl | hv
  · exact lt_of_lt_of_le (Nat.lt_succ_self v) (le_max_left _ _)
  · exact lt_of_lt_of_le (hN v hv) (le_max_right _ _)

private noncomputable def freshAbove (s : Set ℕ) (hs : s.Finite) : ℕ :=
  Classical.choose (exists_gt_of_finite hs)

/-! ### Full First-Order Formulas of `CLKID` -/

/-- Full first-order formulas of `CLKID` over an inductive signature `S`. -/
inductive CLKIDFormula (S : InductiveSignature) : Type
  | atom (a : BaseFormula S ℕ)
  | neg (φ : CLKIDFormula S)
  | and (φ ψ : CLKIDFormula S)
  | or (φ ψ : CLKIDFormula S)
  | imp (φ ψ : CLKIDFormula S)
  | all (x : ℕ) (φ : CLKIDFormula S)
  | ex (x : ℕ) (φ : CLKIDFormula S)

namespace CLKIDFormula

variable {S : InductiveSignature}

/-- The set of free variables occurring in a `CLKID` formula. -/
def freeVars : CLKIDFormula S → Set ℕ
  | .atom a => a.freeVars
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars \ {x}
  | .ex x φ => φ.freeVars \ {x}

@[simp]
theorem freeVars_atom (a : BaseFormula S ℕ) : (CLKIDFormula.atom a).freeVars = a.freeVars := by
  rfl

@[simp]
theorem freeVars_neg (φ : CLKIDFormula S) : (CLKIDFormula.neg φ).freeVars = φ.freeVars := by
  rfl

@[simp]
theorem freeVars_and (φ ψ : CLKIDFormula S) :
    (CLKIDFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  rfl

@[simp]
theorem freeVars_or (φ ψ : CLKIDFormula S) :
    (CLKIDFormula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  rfl

@[simp]
theorem freeVars_imp (φ ψ : CLKIDFormula S) :
    (CLKIDFormula.imp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  rfl

@[simp]
theorem freeVars_all (x : ℕ) (φ : CLKIDFormula S) :
    (CLKIDFormula.all x φ).freeVars = φ.freeVars \ {x} := by
  rfl

@[simp]
theorem freeVars_ex (x : ℕ) (φ : CLKIDFormula S) :
    (CLKIDFormula.ex x φ).freeVars = φ.freeVars \ {x} := by
  rfl

/-- Every `CLKID` formula has only finitely many free variables. -/
theorem freeVars_finite (φ : CLKIDFormula S) : φ.freeVars.Finite := by
  induction φ with
  | atom a => exact a.freeVars_finite
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | all x _ ih => exact ih.sdiff
  | ex x _ ih => exact ih.sdiff

/-- Predicate stating that a `CLKID` formula is an atomic inductive predicate application. -/
def isIndPred : CLKIDFormula S → Prop
  | .atom a => a.isIndPred
  | _ => False

@[simp]
theorem isIndPred_atom (a : BaseFormula S ℕ) : (CLKIDFormula.atom a).isIndPred ↔ a.isIndPred := by
  rfl

@[simp]
theorem isIndPred_neg (φ : CLKIDFormula S) : ¬(CLKIDFormula.neg φ).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_and (φ ψ : CLKIDFormula S) : ¬(CLKIDFormula.and φ ψ).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_or (φ ψ : CLKIDFormula S) : ¬(CLKIDFormula.or φ ψ).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_imp (φ ψ : CLKIDFormula S) : ¬(CLKIDFormula.imp φ ψ).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_all (x : ℕ) (φ : CLKIDFormula S) : ¬(CLKIDFormula.all x φ).isIndPred := by
  exact not_false

@[simp]
theorem isIndPred_ex (x : ℕ) (φ : CLKIDFormula S) : ¬(CLKIDFormula.ex x φ).isIndPred := by
  exact not_false

private theorem avoid_finite (θ : ℕ → S.toLanguage.Term ℕ) (x : ℕ) (φ : CLKIDFormula S) :
    (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w)).Finite :=
  φ.freeVars_finite.union ((φ.freeVars_finite.sdiff).biUnion fun w _ ↦ termVars_finite (θ w))

/-- Capture-avoiding simultaneous substitution `φ[θ]` on `CLKID` formulas. Under a quantifier
binding `x`, the bound variable is renamed strictly above all free variables of the body and all
variables introduced by `θ` on the remaining free variables iff `x` would be captured. -/
noncomputable def subst (θ : ℕ → S.toLanguage.Term ℕ) : CLKIDFormula S → CLKIDFormula S
  | .atom a => .atom (a.subst θ)
  | .neg φ => .neg (φ.subst θ)
  | .and φ ψ => .and (φ.subst θ) (ψ.subst θ)
  | .or φ ψ => .or (φ.subst θ) (ψ.subst θ)
  | .imp φ ψ => .imp (φ.subst θ) (ψ.subst θ)
  | .all x φ => by
      classical
      exact if x ∈ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w) then
        let y := freshAbove (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w))
          (avoid_finite θ x φ)
        .all y (φ.subst fun z ↦ if z = x then .var y else θ z)
      else
        .all x (φ.subst fun z ↦ if z = x then .var x else θ z)
  | .ex x φ => by
      classical
      exact if x ∈ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w) then
        let y := freshAbove (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w))
          (avoid_finite θ x φ)
        .ex y (φ.subst fun z ↦ if z = x then .var y else θ z)
      else
        .ex x (φ.subst fun z ↦ if z = x then .var x else θ z)

@[simp]
theorem subst_atom (θ : ℕ → S.toLanguage.Term ℕ) (a : BaseFormula S ℕ) :
    (CLKIDFormula.atom a).subst θ = .atom (a.subst θ) := by
  rfl

@[simp]
theorem subst_neg (θ : ℕ → S.toLanguage.Term ℕ) (φ : CLKIDFormula S) :
    (CLKIDFormula.neg φ).subst θ = .neg (φ.subst θ) := by
  rfl

@[simp]
theorem subst_and (θ : ℕ → S.toLanguage.Term ℕ) (φ ψ : CLKIDFormula S) :
    (CLKIDFormula.and φ ψ).subst θ = .and (φ.subst θ) (ψ.subst θ) := by
  rfl

@[simp]
theorem subst_or (θ : ℕ → S.toLanguage.Term ℕ) (φ ψ : CLKIDFormula S) :
    (CLKIDFormula.or φ ψ).subst θ = .or (φ.subst θ) (ψ.subst θ) := by
  rfl

@[simp]
theorem subst_imp (θ : ℕ → S.toLanguage.Term ℕ) (φ ψ : CLKIDFormula S) :
    (CLKIDFormula.imp φ ψ).subst θ = .imp (φ.subst θ) (ψ.subst θ) := by
  rfl

/-- Substitution under a universal quantifier preserves the bound variable `x` when `x` is not
captured by `θ`. -/
theorem subst_all_of_not_mem (θ : ℕ → S.toLanguage.Term ℕ) (x : ℕ) (φ : CLKIDFormula S)
    (h : x ∉ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w)) :
    (CLKIDFormula.all x φ).subst θ = .all x (φ.subst fun z ↦ if z = x then .var x else θ z) := by
  simp only [subst, ite_eq_right h]

/-- Substitution under an existential quantifier preserves the bound variable `x` when `x` is not
captured by `θ`. -/
theorem subst_ex_of_not_mem (θ : ℕ → S.toLanguage.Term ℕ) (x : ℕ) (φ : CLKIDFormula S)
    (h : x ∉ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ w)) :
    (CLKIDFormula.ex x φ).subst θ = .ex x (φ.subst fun z ↦ if z = x then .var x else θ z) := by
  simp only [subst, ite_eq_right h]

private theorem freshAbove_congr {s₁ s₂ : Set ℕ} (h : s₁ = s₂) (hs₁ : s₁.Finite)
    (hs₂ : s₂.Finite) : freshAbove s₁ hs₁ = freshAbove s₂ hs₂ := by
  subst h
  rfl

/-- Substitution depends only on the values of `θ` on the free variables of `φ`. -/
theorem subst_congr {φ : CLKIDFormula S} {θ₁ θ₂ : ℕ → S.toLanguage.Term ℕ}
    (h : ∀ w ∈ φ.freeVars, θ₁ w = θ₂ w) :
    φ.subst θ₁ = φ.subst θ₂ := by
  induction φ generalizing θ₁ θ₂ with
  | atom a =>
    rw [subst_atom, subst_atom, BaseFormula.subst_congr h]
  | neg φ ih =>
    rw [subst_neg, subst_neg, ih h]
  | and φ ψ ih₁ ih₂ =>
    rw [subst_and, subst_and, ih₁ fun w hw ↦ h w (Or.inl hw), ih₂ fun w hw ↦ h w (Or.inr hw)]
  | or φ ψ ih₁ ih₂ =>
    rw [subst_or, subst_or, ih₁ fun w hw ↦ h w (Or.inl hw), ih₂ fun w hw ↦ h w (Or.inr hw)]
  | imp φ ψ ih₁ ih₂ =>
    rw [subst_imp, subst_imp, ih₁ fun w hw ↦ h w (Or.inl hw), ih₂ fun w hw ↦ h w (Or.inr hw)]
  | all x φ ih =>
    have hmem : (⋃ w ∈ φ.freeVars \ {x}, termVars (θ₁ w)) =
        ⋃ w ∈ φ.freeVars \ {x}, termVars (θ₂ w) := by
      ext v
      simp only [Set.mem_iUnion, exists_prop]
      constructor <;> rintro ⟨w, hw, hv⟩ <;> refine ⟨w, hw, ?_⟩
      · rwa [← h w hw]
      · rwa [h w hw]
    classical
    simp only [subst]
    split_ifs with h₁ h₂ h₂
    · have hy : freshAbove (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ₁ w))
          (avoid_finite θ₁ x φ) =
          freshAbove (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ₂ w))
            (avoid_finite θ₂ x φ) :=
        freshAbove_congr (congrArg (φ.freeVars ∪ ·) hmem) _ _
      rw [← hy]
      congr 1
      refine ih fun w hw ↦ ?_
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hwx, h w ⟨hw, hwx⟩]
    · exact (h₂ (hmem ▸ h₁)).elim
    · exact (h₁ (hmem.symm ▸ h₂)).elim
    · congr 1
      refine ih fun w hw ↦ ?_
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hwx, h w ⟨hw, hwx⟩]
  | ex x φ ih =>
    have hmem : (⋃ w ∈ φ.freeVars \ {x}, termVars (θ₁ w)) =
        ⋃ w ∈ φ.freeVars \ {x}, termVars (θ₂ w) := by
      ext v
      simp only [Set.mem_iUnion, exists_prop]
      constructor <;> rintro ⟨w, hw, hv⟩ <;> refine ⟨w, hw, ?_⟩
      · rwa [← h w hw]
      · rwa [h w hw]
    classical
    simp only [subst]
    split_ifs with h₁ h₂ h₂
    · have hy : freshAbove (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ₁ w))
          (avoid_finite θ₁ x φ) =
          freshAbove (φ.freeVars ∪ ⋃ w ∈ φ.freeVars \ {x}, termVars (θ₂ w))
            (avoid_finite θ₂ x φ) :=
        freshAbove_congr (congrArg (φ.freeVars ∪ ·) hmem) _ _
      rw [← hy]
      congr 1
      refine ih fun w hw ↦ ?_
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hwx, h w ⟨hw, hwx⟩]
    · exact (h₂ (hmem ▸ h₁)).elim
    · exact (h₁ (hmem.symm ▸ h₂)).elim
    · congr 1
      refine ih fun w hw ↦ ?_
      by_cases hwx : w = x
      · simp [hwx]
      · simp [hwx, h w ⟨hw, hwx⟩]

/-- Identity substitution leaves every `CLKID` formula unchanged. -/
theorem subst_id (φ : CLKIDFormula S) : φ.subst Language.Term.var = φ := by
  induction φ with
  | atom a => rw [subst_atom, BaseFormula.subst_id]
  | neg φ ih => rw [subst_neg, ih]
  | and φ ψ ih₁ ih₂ => rw [subst_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => rw [subst_or, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => rw [subst_imp, ih₁, ih₂]
  | all x φ ih =>
    have hnot : x ∉ ⋃ w ∈ φ.freeVars \ {x},
        termVars (Language.Term.var (L := S.toLanguage) w) := by
      simp
    rw [subst_all_of_not_mem _ x φ hnot]
    have hfun : (fun z ↦ if z = x then .var x else Language.Term.var z) =
        (Language.Term.var : ℕ → S.toLanguage.Term ℕ) := by
      funext z
      by_cases hz : z = x <;> simp [hz]
    rw [hfun, ih]
  | ex x φ ih =>
    have hnot : x ∉ ⋃ w ∈ φ.freeVars \ {x},
        termVars (Language.Term.var (L := S.toLanguage) w) := by
      simp
    rw [subst_ex_of_not_mem _ x φ hnot]
    have hfun : (fun z ↦ if z = x then .var x else Language.Term.var z) =
        (Language.Term.var : ℕ → S.toLanguage.Term ℕ) := by
      funext z
      by_cases hz : z = x <;> simp [hz]
    rw [hfun, ih]

/-- If `φ[θ]` is an atomic formula `.atom a`, then `φ` itself must be atomic. -/
theorem eq_atom_of_subst_eq_atom {φ : CLKIDFormula S} {θ : ℕ → S.toLanguage.Term ℕ}
    {a : BaseFormula S ℕ} (h : φ.subst θ = .atom a) :
    ∃ a', φ = .atom a' ∧ a'.subst θ = a := by
  cases φ with
  | atom a' =>
    rw [subst_atom] at h
    exact ⟨a', rfl, CLKIDFormula.atom.inj h⟩
  | neg _ => simp [subst] at h
  | and _ _ => simp [subst] at h
  | or _ _ => simp [subst] at h
  | imp _ _ => simp [subst] at h
  | all _ _ => simp [subst] at h; split_ifs at h
  | ex _ _ => simp [subst] at h; split_ifs at h

/-- Free variables of a set of `CLKID` formulas. -/
def setFreeVars (Γ : Set (CLKIDFormula S)) : Set ℕ :=
  ⋃ φ ∈ Γ, φ.freeVars

theorem mem_setFreeVars {Γ : Set (CLKIDFormula S)} {x : ℕ} :
    x ∈ setFreeVars Γ ↔ ∃ φ ∈ Γ, x ∈ φ.freeVars := by
  simp [setFreeVars]

/-- Free variables of a `CLKID` sequent `Γ ⊢ Δ`. -/
def seqFreeVars (seq : Sequent (CLKIDFormula S)) : Set ℕ :=
  setFreeVars seq.ant ∪ setFreeVars seq.suc

theorem mem_seqFreeVars {seq : Sequent (CLKIDFormula S)} {x : ℕ} :
    x ∈ seqFreeVars seq ↔
      (∃ φ ∈ seq.ant, x ∈ φ.freeVars) ∨ (∃ φ ∈ seq.suc, x ∈ φ.freeVars) := by
  simp [seqFreeVars, setFreeVars]

theorem seqFreeVars_map_atom (seq : Sequent (BaseFormula S ℕ)) :
    seqFreeVars (seq.map CLKIDFormula.atom) = seq.freeVars := by
  ext x
  rw [mem_seqFreeVars, Sequent.mem_freeVars]
  simp

/-- Substitution applied to a `CLKID` sequent `Γ[θ] ⊢ Δ[θ]`. -/
noncomputable def seqSubst (θ : ℕ → S.toLanguage.Term ℕ) (seq : Sequent (CLKIDFormula S)) :
    Sequent (CLKIDFormula S) :=
  seq.map (CLKIDFormula.subst θ)

@[simp]
theorem seqSubst_ant (θ : ℕ → S.toLanguage.Term ℕ) (seq : Sequent (CLKIDFormula S)) :
    (seqSubst θ seq).ant = CLKIDFormula.subst θ '' seq.ant :=
  Sequent.map_ant _ _

@[simp]
theorem seqSubst_suc (θ : ℕ → S.toLanguage.Term ℕ) (seq : Sequent (CLKIDFormula S)) :
    (seqSubst θ seq).suc = CLKIDFormula.subst θ '' seq.suc :=
  Sequent.map_suc _ _

theorem seqSubst_map_atom (θ : ℕ → S.toLanguage.Term ℕ) (seq : Sequent (BaseFormula S ℕ)) :
    seqSubst θ (seq.map CLKIDFormula.atom) = (seq.subst θ).map CLKIDFormula.atom := by
  ext φ <;> simp [Set.image_image]

end CLKIDFormula

/-! ### Inference Rules of `CLKID` and `CLKID'` -/

/-- Choice of left equality rule: standard `(=L)` in `CLKID` vs. equality-retaining `(=L')` in
`CLKID'`. -/
inductive EqRuleMode : Type
  | eqL
  | eqLa
  deriving DecidableEq

/-- Inference rule applications of `CLKID` and `CLKID'`, covering all structural, equality,
inductive, propositional, and quantifier rules. -/
inductive CLKIDRuleApp (S : InductiveSignature) (Φ : IndDefSet S) : Type
  | axiomRule
  | weak
  | cut (φ : CLKIDFormula S)
  | subst (θ : ℕ → S.toLanguage.Term ℕ)
  | eqLeft (x y : ℕ) (t u : S.toLanguage.Term ℕ)
  | eqR (t : S.toLanguage.Term ℕ)
  | indR {n : ℕ} (P : S.IndPred n) (idx : Fin (Φ.prods P).length)
      (args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ)
  | caseRule {n : ℕ} (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
      (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ)
  | negL (φ : CLKIDFormula S)
  | negR (φ : CLKIDFormula S)
  | andL (φ ψ : CLKIDFormula S)
  | andR (φ ψ : CLKIDFormula S)
  | orL (φ ψ : CLKIDFormula S)
  | orR (φ ψ : CLKIDFormula S)
  | impL (φ ψ : CLKIDFormula S)
  | impR (φ ψ : CLKIDFormula S)
  | allL (x : ℕ) (φ : CLKIDFormula S) (t : S.toLanguage.Term ℕ)
  | allR (x : ℕ) (φ : CLKIDFormula S)
  | exL (x : ℕ) (φ : CLKIDFormula S)
  | exR (x : ℕ) (φ : CLKIDFormula S) (t : S.toLanguage.Term ℕ)

/-- Predicate stating that a `CLKID` rule application is the `(Cut)` rule. -/
def CLKIDRuleApp.isCut {S : InductiveSignature} {Φ : IndDefSet S} : CLKIDRuleApp S Φ → Prop
  | .cut _ => True
  | _ => False

theorem CLKIDRuleApp.isCut_iff {S : InductiveSignature} {Φ : IndDefSet S}
    (r : CLKIDRuleApp S Φ) : r.isCut ↔ ∃ φ, r = .cut φ := by
  cases r <;> simp [isCut]

@[simp]
theorem CLKIDRuleApp.isCut_cut {S : InductiveSignature} {Φ : IndDefSet S}
    (φ : CLKIDFormula S) : (CLKIDRuleApp.cut (Φ := Φ) φ).isCut := by
  trivial

@[simp]
theorem CLKIDRuleApp.isCut_weak {S : InductiveSignature} {Φ : IndDefSet S} :
    ¬(CLKIDRuleApp.weak (S := S) (Φ := Φ)).isCut := by
  exact not_false

/-- Node rule label in a `CLKID` derivation tree: either `(Bud)` or an inference rule. -/
inductive CLKIDNodeRule (S : InductiveSignature) (Φ : IndDefSet S) : Type
  | bud
  | rule (r : CLKIDRuleApp S Φ)

/-- Validity of an inference rule instance `prems / concl` in `CLKID` (`mode = .eqL`) or
`CLKID'` (`mode = .eqLa`). -/
def CLKIDRuleInstance (mode : EqRuleMode) (S : InductiveSignature) (Φ : IndDefSet S) :
    CLKIDRuleApp S Φ → List (Sequent (CLKIDFormula S)) → Sequent (CLKIDFormula S) → Prop
  | .axiomRule, prems, concl =>
      prems = [] ∧ (concl.ant ∩ concl.suc).Nonempty
  | .weak, prems, concl =>
      ∃ prem, prems = [prem] ∧ prem.ant ⊆ concl.ant ∧ prem.suc ⊆ concl.suc
  | .cut φ, prems, concl =>
      ∃ p₁ p₂, prems = [p₁, p₂] ∧
        p₁.ant = concl.ant ∧ p₁.suc = insert φ concl.suc ∧
        p₂.ant = insert φ concl.ant ∧ p₂.suc = concl.suc
  | .subst θ, prems, concl =>
      ∃ prem, prems = [prem] ∧ concl = CLKIDFormula.seqSubst θ prem
  | .eqLeft x y t u, prems, concl =>
      ∃ prem, prems = [prem] ∧ ∃ base : Sequent (CLKIDFormula S),
        concl.ant = insert (.atom (.eq t u))
          (CLKIDFormula.subst (swapSubst x y t u) '' base.ant) ∧
        concl.suc = CLKIDFormula.subst (swapSubst x y t u) '' base.suc ∧
        (match mode with
          | .eqL => prem.ant = CLKIDFormula.subst (swapSubst x y u t) '' base.ant
          | .eqLa => prem.ant = insert (.atom (.eq t u))
              (CLKIDFormula.subst (swapSubst x y u t) '' base.ant)) ∧
        prem.suc = CLKIDFormula.subst (swapSubst x y u t) '' base.suc
  | .eqR t, prems, concl =>
      prems = [] ∧ CLKIDFormula.atom (.eq t t) ∈ concl.suc
  | .indR P idx args, prems, concl =>
      let p := (Φ.prods P).get idx
      ∃ Δ' : Set (CLKIDFormula S),
        concl.suc = insert (.atom (.indPred P (p.instHeadArgs args))) Δ' ∧
        ∃ hlen : prems.length = (p.instAssumptions args).length,
          ∀ (i : Fin prems.length),
            (prems[i]).ant = concl.ant ∧
            (prems[i]).suc =
              insert (.atom ((p.instAssumptions args)[i.1]'(hlen ▸ i.2))) Δ'
  | .caseRule P args fresh, prems, concl =>
      ∃ Γ' : Set (CLKIDFormula S),
        concl.ant = insert (.atom (.indPred P args)) Γ' ∧
        ∃ hlen : prems.length = (Φ.prods P).length,
          ∀ (idx : Fin (Φ.prods P).length),
            let p := (Φ.prods P).get idx
            Function.Injective (fresh idx) ∧
            (∀ k, fresh idx k ∉ CLKIDFormula.seqFreeVars concl) ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).ant =
              Γ' ∪ CLKIDFormula.atom '' {a | a ∈ p.caseEqualities args (fresh idx)} ∪
              CLKIDFormula.atom ''
                {a | a ∈ p.instOrdAssumptions (Language.Term.var ∘ fresh idx)} ∪
              CLKIDFormula.atom '' {a | a ∈ p.caseDescendants (fresh idx)} ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).suc = concl.suc
  | .negL φ, prems, concl =>
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.neg φ) Γ' ∧
        prem.ant = Γ' ∧ prem.suc = insert φ concl.suc
  | .negR φ, prems, concl =>
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.neg φ) Δ' ∧
        prem.ant = insert φ concl.ant ∧ prem.suc = Δ'
  | .andL φ ψ, prems, concl =>
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.and φ ψ) Γ' ∧
        prem.ant = insert φ (insert ψ Γ') ∧ prem.suc = concl.suc
  | .andR φ ψ, prems, concl =>
      ∃ Δ' p₁ p₂, prems = [p₁, p₂] ∧ concl.suc = insert (.and φ ψ) Δ' ∧
        p₁.ant = concl.ant ∧ p₁.suc = insert φ Δ' ∧
        p₂.ant = concl.ant ∧ p₂.suc = insert ψ Δ'
  | .orL φ ψ, prems, concl =>
      ∃ Γ' p₁ p₂, prems = [p₁, p₂] ∧ concl.ant = insert (.or φ ψ) Γ' ∧
        p₁.ant = insert φ Γ' ∧ p₁.suc = concl.suc ∧
        p₂.ant = insert ψ Γ' ∧ p₂.suc = concl.suc
  | .orR φ ψ, prems, concl =>
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.or φ ψ) Δ' ∧
        prem.ant = concl.ant ∧ prem.suc = insert φ (insert ψ Δ')
  | .impL φ ψ, prems, concl =>
      ∃ Γ' p₁ p₂, prems = [p₁, p₂] ∧ concl.ant = insert (.imp φ ψ) Γ' ∧
        p₁.ant = Γ' ∧ p₁.suc = insert φ concl.suc ∧
        p₂.ant = insert ψ Γ' ∧ p₂.suc = concl.suc
  | .impR φ ψ, prems, concl =>
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.imp φ ψ) Δ' ∧
        prem.ant = insert φ concl.ant ∧ prem.suc = insert ψ Δ'
  | .allL x φ t, prems, concl =>
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.all x φ) Γ' ∧
        prem.ant = insert (φ.subst fun z ↦ if z = x then t else .var z) Γ' ∧
        prem.suc = concl.suc
  | .allR x φ, prems, concl =>
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.all x φ) Δ' ∧
        x ∉ CLKIDFormula.setFreeVars concl.ant ∧ x ∉ CLKIDFormula.setFreeVars Δ' ∧
        prem.ant = concl.ant ∧ prem.suc = insert φ Δ'
  | .exL x φ, prems, concl =>
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.ex x φ) Γ' ∧
        x ∉ CLKIDFormula.setFreeVars Γ' ∧ x ∉ CLKIDFormula.setFreeVars concl.suc ∧
        prem.ant = insert φ Γ' ∧ prem.suc = concl.suc
  | .exR x φ t, prems, concl =>
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.ex x φ) Δ' ∧
        prem.ant = concl.ant ∧
        prem.suc = insert (φ.subst fun z ↦ if z = x then t else .var z) Δ'

section RuleInstanceAPI

variable {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
variable {prems : List (Sequent (CLKIDFormula S))} {concl : Sequent (CLKIDFormula S)}

@[simp]
theorem clkidRuleInstance_axiom :
    CLKIDRuleInstance mode S Φ .axiomRule prems concl ↔
      prems = [] ∧ (concl.ant ∩ concl.suc).Nonempty := by
  rfl

@[simp]
theorem clkidRuleInstance_weak :
    CLKIDRuleInstance mode S Φ .weak prems concl ↔
      ∃ prem, prems = [prem] ∧ prem.ant ⊆ concl.ant ∧ prem.suc ⊆ concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_cut {φ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.cut φ) prems concl ↔
      ∃ p₁ p₂, prems = [p₁, p₂] ∧
        p₁.ant = concl.ant ∧ p₁.suc = insert φ concl.suc ∧
        p₂.ant = insert φ concl.ant ∧ p₂.suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_subst {θ : ℕ → S.toLanguage.Term ℕ} :
    CLKIDRuleInstance mode S Φ (.subst θ) prems concl ↔
      ∃ prem, prems = [prem] ∧ concl = CLKIDFormula.seqSubst θ prem := by
  rfl

@[simp]
theorem clkidRuleInstance_eqLeft_eqL {x y : ℕ} {t u : S.toLanguage.Term ℕ} :
    CLKIDRuleInstance .eqL S Φ (.eqLeft x y t u) prems concl ↔
      ∃ prem, prems = [prem] ∧ ∃ base : Sequent (CLKIDFormula S),
        concl.ant = insert (.atom (.eq t u))
          (CLKIDFormula.subst (swapSubst x y t u) '' base.ant) ∧
        concl.suc = CLKIDFormula.subst (swapSubst x y t u) '' base.suc ∧
        prem.ant = CLKIDFormula.subst (swapSubst x y u t) '' base.ant ∧
        prem.suc = CLKIDFormula.subst (swapSubst x y u t) '' base.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_eqLeft_eqLa {x y : ℕ} {t u : S.toLanguage.Term ℕ} :
    CLKIDRuleInstance .eqLa S Φ (.eqLeft x y t u) prems concl ↔
      ∃ prem, prems = [prem] ∧ ∃ base : Sequent (CLKIDFormula S),
        concl.ant = insert (.atom (.eq t u))
          (CLKIDFormula.subst (swapSubst x y t u) '' base.ant) ∧
        concl.suc = CLKIDFormula.subst (swapSubst x y t u) '' base.suc ∧
        prem.ant = insert (.atom (.eq t u))
          (CLKIDFormula.subst (swapSubst x y u t) '' base.ant) ∧
        prem.suc = CLKIDFormula.subst (swapSubst x y u t) '' base.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_eqR {t : S.toLanguage.Term ℕ} :
    CLKIDRuleInstance mode S Φ (.eqR t) prems concl ↔
      prems = [] ∧ CLKIDFormula.atom (.eq t t) ∈ concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_indR {n : ℕ} {P : S.IndPred n} {idx : Fin (Φ.prods P).length}
    {args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ} :
    CLKIDRuleInstance mode S Φ (.indR P idx args) prems concl ↔
      let p := (Φ.prods P).get idx
      ∃ Δ' : Set (CLKIDFormula S),
        concl.suc = insert (.atom (.indPred P (p.instHeadArgs args))) Δ' ∧
        ∃ hlen : prems.length = (p.instAssumptions args).length,
          ∀ (i : Fin prems.length),
            (prems[i]).ant = concl.ant ∧
            (prems[i]).suc =
              insert (.atom ((p.instAssumptions args)[i.1]'(hlen ▸ i.2))) Δ' := by
  rfl

@[simp]
theorem clkidRuleInstance_caseRule {n : ℕ} {P : S.IndPred n}
    {args : Fin n → S.toLanguage.Term ℕ}
    {fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ} :
    CLKIDRuleInstance mode S Φ (.caseRule P args fresh) prems concl ↔
      ∃ Γ' : Set (CLKIDFormula S),
        concl.ant = insert (.atom (.indPred P args)) Γ' ∧
        ∃ hlen : prems.length = (Φ.prods P).length,
          ∀ (idx : Fin (Φ.prods P).length),
            let p := (Φ.prods P).get idx
            Function.Injective (fresh idx) ∧
            (∀ k, fresh idx k ∉ CLKIDFormula.seqFreeVars concl) ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).ant =
              Γ' ∪ CLKIDFormula.atom '' {a | a ∈ p.caseEqualities args (fresh idx)} ∪
              CLKIDFormula.atom ''
                {a | a ∈ p.instOrdAssumptions (Language.Term.var ∘ fresh idx)} ∪
              CLKIDFormula.atom '' {a | a ∈ p.caseDescendants (fresh idx)} ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_negL {φ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.negL φ) prems concl ↔
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.neg φ) Γ' ∧
        prem.ant = Γ' ∧ prem.suc = insert φ concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_negR {φ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.negR φ) prems concl ↔
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.neg φ) Δ' ∧
        prem.ant = insert φ concl.ant ∧ prem.suc = Δ' := by
  rfl

@[simp]
theorem clkidRuleInstance_andL {φ ψ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.andL φ ψ) prems concl ↔
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.and φ ψ) Γ' ∧
        prem.ant = insert φ (insert ψ Γ') ∧ prem.suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_andR {φ ψ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.andR φ ψ) prems concl ↔
      ∃ Δ' p₁ p₂, prems = [p₁, p₂] ∧ concl.suc = insert (.and φ ψ) Δ' ∧
        p₁.ant = concl.ant ∧ p₁.suc = insert φ Δ' ∧
        p₂.ant = concl.ant ∧ p₂.suc = insert ψ Δ' := by
  rfl

@[simp]
theorem clkidRuleInstance_orL {φ ψ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.orL φ ψ) prems concl ↔
      ∃ Γ' p₁ p₂, prems = [p₁, p₂] ∧ concl.ant = insert (.or φ ψ) Γ' ∧
        p₁.ant = insert φ Γ' ∧ p₁.suc = concl.suc ∧
        p₂.ant = insert ψ Γ' ∧ p₂.suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_orR {φ ψ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.orR φ ψ) prems concl ↔
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.or φ ψ) Δ' ∧
        prem.ant = concl.ant ∧ prem.suc = insert φ (insert ψ Δ') := by
  rfl

@[simp]
theorem clkidRuleInstance_impL {φ ψ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.impL φ ψ) prems concl ↔
      ∃ Γ' p₁ p₂, prems = [p₁, p₂] ∧ concl.ant = insert (.imp φ ψ) Γ' ∧
        p₁.ant = Γ' ∧ p₁.suc = insert φ concl.suc ∧
        p₂.ant = insert ψ Γ' ∧ p₂.suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_impR {φ ψ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.impR φ ψ) prems concl ↔
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.imp φ ψ) Δ' ∧
        prem.ant = insert φ concl.ant ∧ prem.suc = insert ψ Δ' := by
  rfl

@[simp]
theorem clkidRuleInstance_allL {x : ℕ} {φ : CLKIDFormula S} {t : S.toLanguage.Term ℕ} :
    CLKIDRuleInstance mode S Φ (.allL x φ t) prems concl ↔
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.all x φ) Γ' ∧
        prem.ant = insert (φ.subst fun z ↦ if z = x then t else .var z) Γ' ∧
        prem.suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_allR {x : ℕ} {φ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.allR x φ) prems concl ↔
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.all x φ) Δ' ∧
        x ∉ CLKIDFormula.setFreeVars concl.ant ∧ x ∉ CLKIDFormula.setFreeVars Δ' ∧
        prem.ant = concl.ant ∧ prem.suc = insert φ Δ' := by
  rfl

@[simp]
theorem clkidRuleInstance_exL {x : ℕ} {φ : CLKIDFormula S} :
    CLKIDRuleInstance mode S Φ (.exL x φ) prems concl ↔
      ∃ Γ' prem, prems = [prem] ∧ concl.ant = insert (.ex x φ) Γ' ∧
        x ∉ CLKIDFormula.setFreeVars Γ' ∧ x ∉ CLKIDFormula.setFreeVars concl.suc ∧
        prem.ant = insert φ Γ' ∧ prem.suc = concl.suc := by
  rfl

@[simp]
theorem clkidRuleInstance_exR {x : ℕ} {φ : CLKIDFormula S} {t : S.toLanguage.Term ℕ} :
    CLKIDRuleInstance mode S Φ (.exR x φ t) prems concl ↔
      ∃ Δ' prem, prems = [prem] ∧ concl.suc = insert (.ex x φ) Δ' ∧
        prem.ant = concl.ant ∧
        prem.suc = insert (φ.subst fun z ↦ if z = x then t else .var z) Δ' := by
  rfl

/-- Any non-equality rule instance valid in `CLKID` is also valid in `CLKID'`. -/
theorem clkidRuleInstance_eqL_to_eqLa_of_ne {r : CLKIDRuleApp S Φ}
    (hne : ∀ x y t u, r ≠ .eqLeft x y t u)
    (h : CLKIDRuleInstance .eqL S Φ r prems concl) :
    CLKIDRuleInstance .eqLa S Φ r prems concl := by
  cases r with
  | eqLeft x y t u => exact (hne x y t u rfl).elim
  | _ => exact h

end RuleInstanceAPI

/-! ### Derivation Trees, Paths, Traces, and Tree-Unfolding in `CLKID` / `CLKID'` -/

/-- A derivation tree in `CLKID` (`mode = .eqL`) or `CLKID'` (`mode = .eqLa`). -/
@[ext]
structure CLKIDDerivationTree (mode : EqRuleMode) (S : InductiveSignature) (Φ : IndDefSet S) where
  /-- Partial function mapping each node `σ ∈ ℕ*` to `(Seq(𝒟, σ), Rule(𝒟, σ))`. -/
  tree : Node → Option (Sequent (CLKIDFormula S) × CLKIDNodeRule S Φ)
  /-- The root node lies in `dom(𝒟)`. -/
  root_mem : (tree []).isSome
  /-- `dom(𝒟)` is prefix-closed. -/
  prefix_closed : ∀ σ₁ σ₂, (tree (σ₁ ++ σ₂)).isSome → (tree σ₁).isSome
  /-- Sibling indices are downward-closed. -/
  child_closed : ∀ σ n m, m ≤ n → (tree (σ ++ [n])).isSome → (tree (σ ++ [m])).isSome
  /-- Buds have no children. -/
  bud_no_child : ∀ σ seq, tree σ = some (seq, .bud) → tree (σ ++ [0]) = none
  /-- Every inner node realizes its inference rule with its children as premises. -/
  rule_valid : ∀ σ seq r, tree σ = some (seq, .rule r) →
    ∃ (prems : List (Sequent (CLKIDFormula S))),
      (∀ i : Fin prems.length, ∃ lbl, tree (σ ++ [i.1]) = some (prems[i], lbl)) ∧
      tree (σ ++ [prems.length]) = none ∧
      CLKIDRuleInstance mode S Φ r prems seq

namespace CLKIDDerivationTree

variable {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}

/-- Domain `dom(𝒟)` of a `CLKID` derivation tree. -/
def dom (D : CLKIDDerivationTree mode S Φ) : Set Node :=
  {σ | (D.tree σ).isSome}

/-- Set of bud nodes `bud(𝒟)` of a `CLKID` derivation tree. -/
def buds (D : CLKIDDerivationTree mode S Φ) : Set Node :=
  {σ | ∃ seq, D.tree σ = some (seq, .bud)}

/-- Set of inner (non-bud) nodes of a `CLKID` derivation tree. -/
def innerNodes (D : CLKIDDerivationTree mode S Φ) : Set Node :=
  {σ | ∃ seq r, D.tree σ = some (seq, .rule r)}

theorem mem_dom (D : CLKIDDerivationTree mode S Φ) {σ : Node} :
    σ ∈ D.dom ↔ (D.tree σ).isSome := by
  rfl

theorem mem_buds (D : CLKIDDerivationTree mode S Φ) {σ : Node} :
    σ ∈ D.buds ↔ ∃ seq, D.tree σ = some (seq, .bud) := by
  rfl

theorem mem_innerNodes (D : CLKIDDerivationTree mode S Φ) {σ : Node} :
    σ ∈ D.innerNodes ↔ ∃ seq r, D.tree σ = some (seq, .rule r) := by
  rfl

theorem buds_subset_dom (D : CLKIDDerivationTree mode S Φ) : D.buds ⊆ D.dom := by
  rintro σ ⟨seq, h⟩
  simp [dom, h]

theorem innerNodes_subset_dom (D : CLKIDDerivationTree mode S Φ) : D.innerNodes ⊆ D.dom := by
  rintro σ ⟨seq, r, h⟩
  simp [dom, h]

theorem innerNodes_eq_dom_diff_buds (D : CLKIDDerivationTree mode S Φ) :
    D.innerNodes = D.dom \ D.buds := by
  ext σ
  simp only [innerNodes, dom, buds, Set.mem_sdiff, Set.mem_ofPred_eq]
  cases h : D.tree σ with
  | none => simp
  | some p =>
    rcases p with ⟨seq, lbl⟩
    cases lbl <;> simp

theorem bud_no_child_any (D : CLKIDDerivationTree mode S Φ) {σ : Node} (hbud : σ ∈ D.buds)
    (n : ℕ) : D.tree (σ ++ [n]) = none := by
  rcases hbud with ⟨seq, hseq⟩
  by_contra hne
  have h0 : (D.tree (σ ++ [0])).isSome :=
    D.child_closed σ n 0 (Nat.zero_le n) (Option.isSome_iff_ne_none.mpr hne)
  rw [D.bud_no_child σ seq hseq] at h0
  simp at h0

theorem bud_not_strict_prefix_dom (D : CLKIDDerivationTree mode S Φ) {σ₁ σ₂ : Node}
    (hbud : σ₁ ∈ D.buds) (hne : σ₂ ≠ []) : σ₁ ++ σ₂ ∉ D.dom := by
  cases σ₂ with
  | nil => exact (hne rfl).elim
  | cons n ns =>
    intro hdom
    have hpre : (D.tree (σ₁ ++ [n])).isSome := by
      have : σ₁ ++ (n :: ns) = (σ₁ ++ [n]) ++ ns := by simp
      rw [this] at hdom
      exact D.prefix_closed (σ₁ ++ [n]) ns hdom
    rw [D.bud_no_child_any hbud n] at hpre
    simp at hpre

/-- The sequent at node `σ ∈ dom(𝒟)`. -/
def seqOf (D : CLKIDDerivationTree mode S Φ) {σ : Node} (h : σ ∈ D.dom) :
    Sequent (CLKIDFormula S) :=
  ((D.tree σ).get h).1

/-- The rule label at node `σ ∈ dom(𝒟)`. -/
def ruleOf (D : CLKIDDerivationTree mode S Φ) {σ : Node} (h : σ ∈ D.dom) : CLKIDNodeRule S Φ :=
  ((D.tree σ).get h).2

/-- The conclusion (root sequent) of a `CLKID` derivation tree. -/
def rootSeq (D : CLKIDDerivationTree mode S Φ) : Sequent (CLKIDFormula S) :=
  D.seqOf D.root_mem

theorem seqOf_nil (D : CLKIDDerivationTree mode S Φ) (h : [] ∈ D.dom) :
    D.seqOf h = D.rootSeq := by
  rfl

theorem tree_eq_some_seqOf_ruleOf (D : CLKIDDerivationTree mode S Φ) {σ : Node} (h : σ ∈ D.dom) :
    D.tree σ = some (D.seqOf h, D.ruleOf h) := by
  simp only [seqOf, ruleOf, Prod.mk.eta]
  exact (Option.some_get h).symm

theorem seqOf_eq_of_tree_eq (D : CLKIDDerivationTree mode S Φ) {σ : Node} {h : σ ∈ D.dom}
    {seq : Sequent (CLKIDFormula S)} {lbl : CLKIDNodeRule S Φ}
    (ht : D.tree σ = some (seq, lbl)) : D.seqOf h = seq := by
  simp [seqOf, ht]

theorem ruleOf_eq_of_tree_eq (D : CLKIDDerivationTree mode S Φ) {σ : Node} {h : σ ∈ D.dom}
    {seq : Sequent (CLKIDFormula S)} {lbl : CLKIDNodeRule S Φ}
    (ht : D.tree σ = some (seq, lbl)) : D.ruleOf h = lbl := by
  simp [ruleOf, ht]

/-- A `CLKID` derivation tree is cut-free if no inner node uses the `(Cut)` rule. -/
def IsCutFree (D : CLKIDDerivationTree mode S Φ) : Prop :=
  ∀ σ seq r, D.tree σ = some (seq, .rule r) → ¬r.isCut

theorem isCutFree_def (D : CLKIDDerivationTree mode S Φ) :
    D.IsCutFree ↔ ∀ σ seq r, D.tree σ = some (seq, .rule r) → ¬r.isCut := by
  rfl

end CLKIDDerivationTree

/-- An infinite path in a `CLKID` derivation tree. -/
structure CLKIDInfPath {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree mode S Φ) where
  /-- The infinite sequence of nodes. -/
  nodes : ℕ → Node
  /-- Every node lies in `dom(𝒟)`. -/
  mem : ∀ i, nodes i ∈ D.dom
  /-- Consecutive nodes satisfy `σ_{i+1} = σ_i n` for some `n ∈ ℕ`. -/
  step : ∀ i, ∃ n : ℕ, nodes (i + 1) = nodes i ++ [n]

/-- Single-step progress condition for a `CLKID` trace at rule `r` going to child `c`. -/
def CLKIDIsProgressStep {S : InductiveSignature} {Φ : IndDefSet S} :
    CLKIDRuleApp S Φ → ℕ → CLKIDFormula S → CLKIDFormula S → Prop
  | .caseRule P args fresh, c, τ₀, τ₁ =>
      τ₀ = .atom (.indPred P args) ∧
      ∃ hc : c < (Φ.prods P).length,
        ∃ a ∈ ((Φ.prods P).get ⟨c, hc⟩).caseDescendants (fresh ⟨c, hc⟩), τ₁ = .atom a
  | _, _, _, _ => False

/-- Single-step trace relation in `CLKID` / `CLKID'` across rule `r` to child `c`. -/
def CLKIDTraceStep {S : InductiveSignature} {Φ : IndDefSet S} :
    CLKIDRuleApp S Φ → ℕ → CLKIDFormula S → CLKIDFormula S → Prop
  | .subst θ, _, τ₀, τ₁ => τ₀ = τ₁.subst θ
  | .eqLeft x y t u, _, τ₀, τ₁ =>
      ∃ φ : CLKIDFormula S,
        τ₀ = φ.subst (swapSubst x y t u) ∧ τ₁ = φ.subst (swapSubst x y u t)
  | .caseRule P args fresh, c, τ₀, τ₁ =>
      CLKIDIsProgressStep (.caseRule P args fresh) c τ₀ τ₁ ∨ τ₁ = τ₀
  | _, _, τ₀, τ₁ => τ₁ = τ₀

section TraceStepAPI

variable {S : InductiveSignature} {Φ : IndDefSet S}

@[simp]
theorem clkidIsProgressStep_caseRule {n : ℕ} (P : S.IndPred n)
    (args : Fin n → S.toLanguage.Term ℕ)
    (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ)
    (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDIsProgressStep (.caseRule P args fresh) c τ₀ τ₁ ↔
      τ₀ = .atom (.indPred P args) ∧
      ∃ hc : c < (Φ.prods P).length,
        ∃ a ∈ ((Φ.prods P).get ⟨c, hc⟩).caseDescendants (fresh ⟨c, hc⟩), τ₁ = .atom a := by
  rfl

@[simp]
theorem clkidIsProgressStep_eqLeft (x y : ℕ) (t u : S.toLanguage.Term ℕ) (c : ℕ)
    (τ₀ τ₁ : CLKIDFormula S) :
    ¬CLKIDIsProgressStep (Φ := Φ) (.eqLeft x y t u) c τ₀ τ₁ := by
  exact not_false

theorem clkidIsProgressStep_iff {r : CLKIDRuleApp S Φ} {c : ℕ} {τ₀ τ₁ : CLKIDFormula S} :
    CLKIDIsProgressStep r c τ₀ τ₁ ↔
      ∃ (n : ℕ) (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
        (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ),
        r = .caseRule P args fresh ∧ τ₀ = .atom (.indPred P args) ∧
        ∃ hc : c < (Φ.prods P).length,
          ∃ a ∈ ((Φ.prods P).get ⟨c, hc⟩).caseDescendants (fresh ⟨c, hc⟩), τ₁ = .atom a := by
  cases r with
  | caseRule P args fresh =>
    constructor
    · intro h
      exact ⟨_, P, args, fresh, rfl, h⟩
    · rintro ⟨_, P', args', fresh', heq, h⟩
      injection heq with hn hP hargs hfresh
      subst hn
      cases eq_of_heq hP
      cases eq_of_heq hargs
      cases eq_of_heq hfresh
      exact h
  | _ => simp [CLKIDIsProgressStep]

@[simp]
theorem clkidTraceStep_axiomRule (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (Φ := Φ) .axiomRule c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem clkidTraceStep_weak (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (Φ := Φ) .weak c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem clkidTraceStep_cut (φ : CLKIDFormula S) (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (Φ := Φ) (.cut φ) c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem clkidTraceStep_subst (θ : ℕ → S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (Φ := Φ) (.subst θ) c τ₀ τ₁ ↔ τ₀ = τ₁.subst θ := by
  rfl

@[simp]
theorem clkidTraceStep_eqLeft (x y : ℕ) (t u : S.toLanguage.Term ℕ) (c : ℕ)
    (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (Φ := Φ) (.eqLeft x y t u) c τ₀ τ₁ ↔
      ∃ φ : CLKIDFormula S,
        τ₀ = φ.subst (swapSubst x y t u) ∧ τ₁ = φ.subst (swapSubst x y u t) := by
  rfl

@[simp]
theorem clkidTraceStep_eqR (t : S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (Φ := Φ) (.eqR t) c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem clkidTraceStep_indR {n : ℕ} (P : S.IndPred n) (idx : Fin (Φ.prods P).length)
    (args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ)
    (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (.indR P idx args) c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem clkidTraceStep_caseRule {n : ℕ} (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
    (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ)
    (c : ℕ) (τ₀ τ₁ : CLKIDFormula S) :
    CLKIDTraceStep (.caseRule P args fresh) c τ₀ τ₁ ↔
      CLKIDIsProgressStep (.caseRule P args fresh) c τ₀ τ₁ ∨ τ₁ = τ₀ := by
  rfl

end TraceStepAPI

/-- An infinite trace following the tail `(σ_{p + k})_{k ≥ 0}` of a `CLKID` infinite path. -/
def CLKIDIsInfTrace {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree mode S Φ} (π : CLKIDInfPath D) (p : ℕ)
    (τ : ℕ → CLKIDFormula S) : Prop :=
  (∀ k, τ k ∈ (D.seqOf (π.mem (p + k))).ant ∧ (τ k).isIndPred) ∧
  ∀ k, ∃ (r : CLKIDRuleApp S Φ) (c : ℕ),
    D.ruleOf (π.mem (p + k)) = .rule r ∧
    π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
    CLKIDTraceStep r c (τ k) (τ (k + 1))

/-- Position `k` is a progress point of a trace `τ` following tail `p` of path `π`. -/
def CLKIDIsProgressPoint {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree mode S Φ} (π : CLKIDInfPath D) (p : ℕ)
    (τ : ℕ → CLKIDFormula S) (k : ℕ) : Prop :=
  ∃ (r : CLKIDRuleApp S Φ) (c : ℕ),
    D.ruleOf (π.mem (p + k)) = .rule r ∧
    π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
    CLKIDIsProgressStep r c (τ k) (τ (k + 1))

/-- An infinite `CLKID` trace is infinitely progressing if it has infinitely many progress
points. -/
def CLKIDIsInfProgressing {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree mode S Φ} (π : CLKIDInfPath D) (p : ℕ)
    (τ : ℕ → CLKIDFormula S) : Prop :=
  CLKIDIsInfTrace π p τ ∧ ∀ N, ∃ k ≥ N, CLKIDIsProgressPoint π p τ k

/-- The global trace condition for a `CLKID` / `CLKID'` derivation tree. -/
def CLKIDSatisfiesGTC {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree mode S Φ) : Prop :=
  ∀ π : CLKIDInfPath D, ∃ (p : ℕ) (τ : ℕ → CLKIDFormula S), CLKIDIsInfProgressing π p τ

theorem clkidIsInfTrace_def {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree mode S Φ} (π : CLKIDInfPath D) (p : ℕ)
    (τ : ℕ → CLKIDFormula S) :
    CLKIDIsInfTrace π p τ ↔
      (∀ k, τ k ∈ (D.seqOf (π.mem (p + k))).ant ∧ (τ k).isIndPred) ∧
      ∀ k, ∃ (r : CLKIDRuleApp S Φ) (c : ℕ),
        D.ruleOf (π.mem (p + k)) = .rule r ∧
        π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
        CLKIDTraceStep r c (τ k) (τ (k + 1)) := by
  rfl

theorem clkidIsProgressPoint_def {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree mode S Φ} (π : CLKIDInfPath D) (p : ℕ)
    (τ : ℕ → CLKIDFormula S) (k : ℕ) :
    CLKIDIsProgressPoint π p τ k ↔
      ∃ (r : CLKIDRuleApp S Φ) (c : ℕ),
        D.ruleOf (π.mem (p + k)) = .rule r ∧
        π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
        CLKIDIsProgressStep r c (τ k) (τ (k + 1)) := by
  rfl

theorem clkidIsInfProgressing_def {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    {D : CLKIDDerivationTree mode S Φ} (π : CLKIDInfPath D) (p : ℕ)
    (τ : ℕ → CLKIDFormula S) :
    CLKIDIsInfProgressing π p τ ↔
      CLKIDIsInfTrace π p τ ∧ ∀ N, ∃ k ≥ N, CLKIDIsProgressPoint π p τ k := by
  rfl

theorem clkidSatisfiesGTC_def {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}
    (D : CLKIDDerivationTree mode S Φ) :
    CLKIDSatisfiesGTC D ↔
      ∀ π : CLKIDInfPath D, ∃ (p : ℕ) (τ : ℕ → CLKIDFormula S),
        CLKIDIsInfProgressing π p τ := by
  rfl

/-- A cyclic pre-proof in `CLKID` (`mode = .eqL`) or `CLKID'` (`mode = .eqLa`). -/
structure CLKIDPreProof (mode : EqRuleMode) (S : InductiveSignature) (Φ : IndDefSet S) where
  /-- The underlying finite derivation tree. -/
  D : CLKIDDerivationTree mode S Φ
  /-- Finiteness of `dom(𝒟)`. -/
  dom_finite : D.dom.Finite
  /-- Companion map sending each bud to an inner node with the same sequent. -/
  companion : ∀ σ, σ ∈ D.buds → Node
  /-- Every companion is an inner node. -/
  companion_inner : ∀ σ (h : σ ∈ D.buds), companion σ h ∈ D.innerNodes
  /-- Every companion carries the same sequent as its bud. -/
  companion_seq : ∀ σ (h : σ ∈ D.buds),
    D.seqOf (D.innerNodes_subset_dom (companion_inner σ h)) = D.seqOf (D.buds_subset_dom h)

namespace CLKIDPreProof

variable {mode : EqRuleMode} {S : InductiveSignature} {Φ : IndDefSet S}

/-- The root of a `CLKID` pre-proof is always an inner node. -/
theorem root_inner (P : CLKIDPreProof mode S Φ) : [] ∈ P.D.innerNodes := by
  rw [P.D.innerNodes_eq_dom_diff_buds]
  refine ⟨P.D.root_mem, fun hbud ↦ ?_⟩
  have hcomp := P.companion_inner [] hbud
  have hcomp_dom := P.D.innerNodes_subset_dom hcomp
  cases h : P.companion [] hbud with
  | nil =>
    rw [h, P.D.innerNodes_eq_dom_diff_buds] at hcomp
    exact hcomp.2 hbud
  | cons n ns =>
    have hnot := P.D.bud_not_strict_prefix_dom hbud (List.cons_ne_nil n ns)
    rw [List.nil_append, ← h] at hnot
    exact hnot hcomp_dom

/-- Single unfolding step from an inner node `cur` along child index `n`. -/
noncomputable def unfoldStep (P : CLKIDPreProof mode S Φ) (cur : Node) (n : ℕ) : Option Node := by
  classical
  exact if h : cur ++ [n] ∈ P.D.buds then
    some (P.companion (cur ++ [n]) h)
  else if cur ++ [n] ∈ P.D.dom then
    some (cur ++ [n])
  else
    none

/-- Follow a path suffix `σ` from an inner node `start` through the cyclic pre-proof. -/
noncomputable def unfoldNodeFrom (P : CLKIDPreProof mode S Φ) : Node → List ℕ → Option Node
  | start, [] => some start
  | start, n :: ns => (P.unfoldStep start n).bind fun nxt ↦ P.unfoldNodeFrom nxt ns

/-- Map a node `σ` in the tree-unfolding to the corresponding inner node of `P.D`. -/
noncomputable def unfoldNode (P : CLKIDPreProof mode S Φ) (σ : Node) : Option Node :=
  P.unfoldNodeFrom [] σ

theorem unfoldStep_of_mem_buds (P : CLKIDPreProof mode S Φ) {cur : Node} {n : ℕ}
    (hbud : cur ++ [n] ∈ P.D.buds) :
    P.unfoldStep cur n = some (P.companion (cur ++ [n]) hbud) := by
  classical
  simp [unfoldStep, hbud]

theorem unfoldStep_of_not_mem_buds_of_mem_dom (P : CLKIDPreProof mode S Φ) {cur : Node} {n : ℕ}
    (hnbud : cur ++ [n] ∉ P.D.buds) (hdom : cur ++ [n] ∈ P.D.dom) :
    P.unfoldStep cur n = some (cur ++ [n]) := by
  classical
  simp [unfoldStep, hnbud, hdom]

theorem unfoldStep_of_not_mem_dom (P : CLKIDPreProof mode S Φ) {cur : Node} {n : ℕ}
    (hndom : cur ++ [n] ∉ P.D.dom) :
    P.unfoldStep cur n = none := by
  classical
  have hnbud : cur ++ [n] ∉ P.D.buds := fun h ↦ hndom (P.D.buds_subset_dom h)
  simp [unfoldStep, hnbud, hndom]

theorem unfoldStep_inner (P : CLKIDPreProof mode S Φ) {cur nxt : Node} {n : ℕ}
    (h : P.unfoldStep cur n = some nxt) : nxt ∈ P.D.innerNodes := by
  classical
  simp only [unfoldStep] at h
  split_ifs at h with hbud hdom
  · injection h with h
    rw [← h]
    exact P.companion_inner (cur ++ [n]) hbud
  · injection h with h
    rw [← h, P.D.innerNodes_eq_dom_diff_buds]
    exact ⟨hdom, hbud⟩

theorem unfoldStep_seq (P : CLKIDPreProof mode S Φ) {cur nxt : Node} {n : ℕ}
    (h : P.unfoldStep cur n = some nxt) :
    ∃ (hdom : cur ++ [n] ∈ P.D.dom),
      P.D.seqOf (P.D.innerNodes_subset_dom (P.unfoldStep_inner h)) = P.D.seqOf hdom := by
  classical
  simp only [unfoldStep] at h
  split_ifs at h with hbud hdom
  · injection h with h'
    refine ⟨P.D.buds_subset_dom hbud, ?_⟩
    subst h'
    exact P.companion_seq (cur ++ [n]) hbud
  · injection h with h'
    refine ⟨hdom, ?_⟩
    subst h'
    rfl

theorem unfoldStep_isSome_iff (P : CLKIDPreProof mode S Φ) (cur : Node) (n : ℕ) :
    (P.unfoldStep cur n).isSome ↔ cur ++ [n] ∈ P.D.dom := by
  classical
  simp only [unfoldStep]
  split_ifs with hbud hdom
  · simp [P.D.buds_subset_dom hbud]
  · simp [hdom]
  · simp [hdom]

theorem unfoldNodeFrom_nil (P : CLKIDPreProof mode S Φ) (start : Node) :
    P.unfoldNodeFrom start [] = some start := by
  rfl

theorem unfoldNodeFrom_cons (P : CLKIDPreProof mode S Φ) (start : Node) (n : ℕ) (ns : List ℕ) :
    P.unfoldNodeFrom start (n :: ns) =
      (P.unfoldStep start n).bind fun nxt ↦ P.unfoldNodeFrom nxt ns := by
  rfl

theorem unfoldNodeFrom_append (P : CLKIDPreProof mode S Φ) (start : Node) (σ₁ σ₂ : List ℕ) :
    P.unfoldNodeFrom start (σ₁ ++ σ₂) =
      (P.unfoldNodeFrom start σ₁).bind fun cur ↦ P.unfoldNodeFrom cur σ₂ := by
  induction σ₁ generalizing start with
  | nil => simp [unfoldNodeFrom_nil]
  | cons n ns ih =>
    simp only [List.cons_append, unfoldNodeFrom_cons]
    cases h : P.unfoldStep start n with
    | none => rfl
    | some nxt => simpa using ih nxt

theorem unfoldNode_append (P : CLKIDPreProof mode S Φ) (σ₁ σ₂ : Node) :
    P.unfoldNode (σ₁ ++ σ₂) = (P.unfoldNode σ₁).bind fun cur ↦ P.unfoldNodeFrom cur σ₂ :=
  P.unfoldNodeFrom_append [] σ₁ σ₂

theorem unfoldNodeFrom_inner (P : CLKIDPreProof mode S Φ) {start cur : Node} {σ : List ℕ}
    (hstart : start ∈ P.D.innerNodes) (h : P.unfoldNodeFrom start σ = some cur) :
    cur ∈ P.D.innerNodes := by
  induction σ generalizing start with
  | nil =>
    rw [unfoldNodeFrom_nil] at h
    injection h with h'
    rwa [← h']
  | cons n ns ih =>
    rw [unfoldNodeFrom_cons] at h
    cases hs : P.unfoldStep start n with
    | none => simp [hs] at h
    | some nxt =>
      simp only [hs, Option.bind_some] at h
      exact ih (P.unfoldStep_inner hs) h

theorem unfoldNode_inner (P : CLKIDPreProof mode S Φ) {σ cur : Node}
    (h : P.unfoldNode σ = some cur) : cur ∈ P.D.innerNodes :=
  P.unfoldNodeFrom_inner P.root_inner h

theorem unfoldNode_eq_self_of_inner (P : CLKIDPreProof mode S Φ) {σ : Node}
    (h : σ ∈ P.D.innerNodes) : P.unfoldNode σ = some σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton τ n ih =>
    have hdom : τ ++ [n] ∈ P.D.dom := P.D.innerNodes_subset_dom h
    have hτ_dom : τ ∈ P.D.dom := P.D.prefix_closed τ [n] hdom
    have hτ_inner : τ ∈ P.D.innerNodes := by
      rw [P.D.innerNodes_eq_dom_diff_buds]
      exact ⟨hτ_dom, fun hbud ↦ P.D.bud_not_strict_prefix_dom hbud (List.cons_ne_nil n []) hdom⟩
    have hnotbud : τ ++ [n] ∉ P.D.buds := by
      rw [P.D.innerNodes_eq_dom_diff_buds] at h
      exact h.2
    rw [P.unfoldNode_append, ih hτ_inner, Option.bind_some, unfoldNodeFrom_cons,
      P.unfoldStep_of_not_mem_buds_of_mem_dom hnotbud hdom, Option.bind_some, unfoldNodeFrom_nil]

/-- The tree-unfolding of a `CLKID` / `CLKID'` cyclic pre-proof. -/
noncomputable def treeUnfolding (P : CLKIDPreProof mode S Φ) :
    CLKIDDerivationTree mode S Φ where
  tree σ := (P.unfoldNode σ).bind P.D.tree
  root_mem := by
    simp only [unfoldNode, unfoldNodeFrom_nil, Option.bind_some]
    exact P.D.root_mem
  prefix_closed σ₁ σ₂ h := by
    rw [P.unfoldNode_append] at h
    cases hu : P.unfoldNode σ₁ with
    | none => simp [hu] at h
    | some cur =>
      simp only [Option.bind_some]
      exact P.D.innerNodes_subset_dom (P.unfoldNode_inner hu)
  child_closed σ n m hmn h := by
    rw [P.unfoldNode_append] at h ⊢
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at h
    | some cur =>
      simp only [hu, Option.bind_some, unfoldNodeFrom_cons, unfoldNodeFrom_nil] at h ⊢
      cases hsn : P.unfoldStep cur n with
      | none => simp [hsn] at h
      | some nxt =>
        have hdom_n : cur ++ [n] ∈ P.D.dom :=
          (P.unfoldStep_isSome_iff cur n).mp (by simp [hsn])
        have hsm_some : (P.unfoldStep cur m).isSome :=
          (P.unfoldStep_isSome_iff cur m).mpr (P.D.child_closed cur n m hmn hdom_n)
        rcases Option.isSome_iff_exists.mp hsm_some with ⟨nxt', hsm⟩
        simp only [hsm, Option.bind_some]
        exact P.D.innerNodes_subset_dom (P.unfoldStep_inner hsm)
  bud_no_child σ seq h := by
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at h
    | some cur =>
      simp only [hu, Option.bind_some] at h
      have hinner := P.unfoldNode_inner hu
      rw [P.D.innerNodes_eq_dom_diff_buds] at hinner
      exact (hinner.2 ⟨seq, h⟩).elim
  rule_valid σ seq r h := by
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at h
    | some cur =>
      simp only [hu, Option.bind_some] at h
      rcases P.D.rule_valid cur seq r h with ⟨prems, hprems, hnone, hinst⟩
      refine ⟨prems, ?_, ?_, hinst⟩
      · intro i
        rcases hprems i with ⟨lbl, htree_i⟩
        have hdom_i : cur ++ [i.1] ∈ P.D.dom := by simp [CLKIDDerivationTree.dom, htree_i]
        have hs_some : (P.unfoldStep cur i.1).isSome :=
          (P.unfoldStep_isSome_iff cur i.1).mpr hdom_i
        rcases Option.isSome_iff_exists.mp hs_some with ⟨nxt, hs⟩
        rcases P.unfoldStep_seq hs with ⟨_, hseq_eq⟩
        have hnxt_dom := P.D.innerNodes_subset_dom (P.unfoldStep_inner hs)
        refine ⟨P.D.ruleOf hnxt_dom, ?_⟩
        rw [P.unfoldNode_append, hu, Option.bind_some, unfoldNodeFrom_cons, hs, Option.bind_some,
          unfoldNodeFrom_nil, Option.bind_some, P.D.tree_eq_some_seqOf_ruleOf hnxt_dom]
        congr 2
        rw [hseq_eq, P.D.seqOf_eq_of_tree_eq htree_i]
      · rw [P.unfoldNode_append, hu, Option.bind_some, unfoldNodeFrom_cons]
        have hs_none : P.unfoldStep cur prems.length = none := by
          rw [← Option.not_isSome_iff_eq_none, P.unfoldStep_isSome_iff]
          simp [CLKIDDerivationTree.dom, hnone]
        simp [hs_none]

theorem treeUnfolding_tree (P : CLKIDPreProof mode S Φ) (σ : Node) :
    P.treeUnfolding.tree σ = (P.unfoldNode σ).bind P.D.tree := by
  rfl

theorem unfoldNode_isSome_iff_mem_treeUnfolding_dom (P : CLKIDPreProof mode S Φ) (σ : Node) :
    (P.unfoldNode σ).isSome ↔ σ ∈ P.treeUnfolding.dom := by
  rw [CLKIDDerivationTree.mem_dom, treeUnfolding_tree]
  cases hu : P.unfoldNode σ with
  | none => simp
  | some cur =>
    simp only [Option.isSome_some, Option.bind_some, true_iff]
    exact P.D.innerNodes_subset_dom (P.unfoldNode_inner hu)

end CLKIDPreProof

/-- A cyclic proof in `CLKID` (`mode = .eqL`) or `CLKID'` (`mode = .eqLa`). -/
structure CLKIDProof (mode : EqRuleMode) (S : InductiveSignature) (Φ : IndDefSet S)
    extends CLKIDPreProof mode S Φ where
  /-- The tree-unfolding satisfies the global trace condition. -/
  gtc : CLKIDSatisfiesGTC toCLKIDPreProof.treeUnfolding

/-- A sequent is provable in `CLKID` if there exists a `CLKID` proof with that conclusion. -/
def ProvableCLKID (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) : Prop :=
  ∃ P : CLKIDProof .eqL S Φ, P.D.rootSeq = seq

/-- A sequent is cut-free provable in `CLKID` if it admits a cut-free `CLKID` proof. -/
def CutFreeProvableCLKID (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) : Prop :=
  ∃ P : CLKIDProof .eqL S Φ, P.D.rootSeq = seq ∧ P.D.IsCutFree

/-- A sequent is provable in `CLKID'` if there exists a `CLKID'` proof with that conclusion. -/
def ProvableCLKIDa (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) : Prop :=
  ∃ P : CLKIDProof .eqLa S Φ, P.D.rootSeq = seq

/-- A sequent is cut-free provable in `CLKID'` if it admits a cut-free `CLKID'` proof. -/
def CutFreeProvableCLKIDa (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) : Prop :=
  ∃ P : CLKIDProof .eqLa S Φ, P.D.rootSeq = seq ∧ P.D.IsCutFree

theorem provableCLKID_def (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) :
    ProvableCLKID S Φ seq ↔ ∃ P : CLKIDProof .eqL S Φ, P.D.rootSeq = seq := by
  rfl

theorem cutFreeProvableCLKID_def (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) :
    CutFreeProvableCLKID S Φ seq ↔
      ∃ P : CLKIDProof .eqL S Φ, P.D.rootSeq = seq ∧ P.D.IsCutFree := by
  rfl

theorem provableCLKIDa_def (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) :
    ProvableCLKIDa S Φ seq ↔ ∃ P : CLKIDProof .eqLa S Φ, P.D.rootSeq = seq := by
  rfl

theorem cutFreeProvableCLKIDa_def (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (CLKIDFormula S)) :
    CutFreeProvableCLKIDa S Φ seq ↔
      ∃ P : CLKIDProof .eqLa S Φ, P.D.rootSeq = seq ∧ P.D.IsCutFree := by
  rfl

end Papers.arxiv_2203_05791
