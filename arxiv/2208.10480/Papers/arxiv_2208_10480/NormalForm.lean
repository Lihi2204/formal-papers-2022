module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Krebs, Howard Straubing, "Regular
   languages defined by first-order formulas without quantifier alternation", arXiv:2208.10480,
   https://arxiv.org/abs/2208.10480. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Computability.Language
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Iterated Differences of Monotone Propositional Formulas (Section 4)

This module formalizes Section 4 (`\label{section.differencing}`, `main.tex:193-246`) of
Andreas Krebs and Howard Straubing, *Regular languages defined by first-order formulas without
quantifier alternation* (`arXiv:2208.10480`), expressing every propositional formula over a finite
set of variables as an iterated difference of monotone formulas (Hausdorff normal form).

## Main definitions

* `Papers.arxiv_2208_10480.satSet`, `Papers.arxiv_2208_10480.PropEquiv`: satisfying assignments
  and semantic equivalence of propositional formulas (`Cslib.Logic.PL.Proposition`).
* `Papers.arxiv_2208_10480.IsMonotone`, `Papers.arxiv_2208_10480.IsNegFree`,
  `Papers.arxiv_2208_10480.IsPosFormula`: semantic monotonicity and negation-free syntactic
  fragments.
* `Papers.arxiv_2208_10480.propDiff`, `Papers.arxiv_2208_10480.IsNormalForm`,
  `Papers.arxiv_2208_10480.iterDiffProp`: iterated differences of monotone formulas.

## Main results

* `Papers.arxiv_2208_10480.isMonotone_iff_isUpperSet`: monotonicity via single-variable flips
  is equivalent to upward closure under the pointwise order on `V → Bool`.
* `Papers.arxiv_2208_10480.isMonotone_iff_exists_isNegFree`: a formula is monotone iff it is
  equivalent to a negation-free formula (`main.tex:197`).
* `Papers.arxiv_2208_10480.upperClosure_sdiff_ssubset`: Claim 4 (`main.tex:224-227`) in full
  poset generality (`↑(↑X \ X) ⊂ ↑X` for nonempty `X`), together with its specialization
  `upperClosure_sdiff_ssubset_bitstring` to bit strings `Fin k → Bool`.
* `Papers.arxiv_2208_10480.proposition_normal_form`: Proposition 3
  (`\label{proposition.normalform}`, `main.tex:205-207`) — every propositional formula over a
  finite variable set is equivalent to a formula in normal form.
* `Papers.arxiv_2208_10480.exists_iterDiff_posFormula`: every satisfiable propositional formula
  is equivalent to an iterated difference of positive (non-`⊥`, negation-free) formulas.
* `Papers.arxiv_2208_10480.example_corrected_normal_form` and
  `Papers.arxiv_2208_10480.example_printed_formula_not_equiv`: verification of the Section 4
  example (`main.tex:237-245`), proving equivalence of the corrected normal form and a
  counterexample to the swapped printed display on `main.tex:245`.
-/

public section

namespace Papers.arxiv_2208_10480

open Cslib.Logic.PL

universe u

variable {V : Type u}

/-! ### Satisfying assignments, monotonicity, and negation-free formulas -/

/-- The set of Boolean assignments satisfying a propositional formula `φ`. -/
def satSet (φ : Proposition V) : Set (V → Bool) :=
  {σ | φ.eval σ = true}

@[simp]
theorem mem_satSet {φ : Proposition V} {σ : V → Bool} :
    σ ∈ satSet φ ↔ φ.eval σ = true :=
  Iff.rfl

@[simp]
theorem satSet_falsum : satSet (.falsum : Proposition V) = ∅ := by
  ext σ
  simp [satSet]

/-- Semantic equivalence of two propositional formulas over `V`. -/
def PropEquiv (φ ψ : Proposition V) : Prop :=
  ∀ σ : V → Bool, φ.eval σ = ψ.eval σ

/-- Semantic equivalence coincides with equality of satisfying assignment sets. -/
theorem propEquiv_iff_satSet_eq {φ ψ : Proposition V} :
    PropEquiv φ ψ ↔ satSet φ = satSet ψ := by
  constructor
  · intro h
    ext σ
    simp [satSet, h σ]
  · intro h σ
    have hσ : φ.eval σ = true ↔ ψ.eval σ = true := by
      simpa [satSet] using Set.ext_iff.mp h σ
    cases h₁ : φ.eval σ <;> cases h₂ : ψ.eval σ <;> simp_all

/-- Evaluation of a propositional formula in `Language A` coincides pointwise with its Boolean
evaluation on the membership indicator vector. -/
theorem prop_eval_mem_language_iff {A : Type*} (φ : Proposition V) (f : V → Language A)
    (w : List A) :
    w ∈ φ.eval f ↔ φ.eval (fun v ↦ @decide (w ∈ f v) (Classical.propDecidable _)) = true := by
  classical
  induction φ with
  | atom v =>
    change w ∈ f v ↔ decide (w ∈ f v) = true
    simp
  | falsum =>
    change False ↔ false = true
    simp
  | and φ ψ ih₁ ih₂ =>
    change (w ∈ φ.eval f ∧ w ∈ ψ.eval f) ↔ (φ.eval _ && ψ.eval _) = true
    simp [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    change (w ∈ φ.eval f ∨ w ∈ ψ.eval f) ↔ (φ.eval _ || ψ.eval _) = true
    simp [ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    have himp : w ∈ (φ.imp ψ).eval f ↔ (w ∈ φ.eval f → w ∈ ψ.eval f) := by
      change w ∈ φ.eval f ⇨ ψ.eval f ↔ _
      rw [himp_eq]
      change (w ∈ ψ.eval f ∨ w ∉ φ.eval f) ↔ _
      tauto
    rw [himp, Proposition.eval_imp_bool, ih₁, ih₂]
    cases φ.eval (fun v ↦ @decide (w ∈ f v) (Classical.propDecidable _)) <;>
      cases ψ.eval (fun v ↦ @decide (w ∈ f v) (Classical.propDecidable _)) <;> simp

/-- Semantically equivalent propositional formulas evaluate to the same language on any
assignment of atoms to languages. -/
theorem propEquiv_eval_language {A : Type*} {φ ψ : Proposition V} (h : PropEquiv φ ψ)
    (f : V → Language A) :
    φ.eval f = ψ.eval f := by
  ext w
  rw [prop_eval_mem_language_iff, prop_eval_mem_language_iff, h]

/-- A propositional formula is monotone (Section 4, `main.tex:197`) if changing a single variable
from `false` to `true` preserves satisfaction. -/
def IsMonotone (φ : Proposition V) : Prop :=
  ∀ (σ τ : V → Bool) (v : V), (∀ x, x ≠ v → τ x = σ x) → τ v = true →
    φ.eval σ = true → φ.eval τ = true

/-- Over a finite set of variables, single-variable monotonicity is equivalent to upward closure of
`satSet φ` under the pointwise Boolean order (`main.tex:217`). -/
theorem isMonotone_iff_isUpperSet [Finite V] {φ : Proposition V} :
    IsMonotone φ ↔ IsUpperSet (satSet φ) := by
  classical
  let := Fintype.ofFinite V
  constructor
  · intro hmono σ τ hστ hσ
    have hstep : ∀ (n : ℕ) (σ τ : V → Bool), σ ≤ τ →
        (Finset.univ.filter fun v : V ↦ σ v ≠ τ v).card = n →
        φ.eval σ = true → φ.eval τ = true := by
      intro n
      induction n with
      | zero =>
        intro σ τ _ hcard hσ
        have hemp : (Finset.univ.filter fun v : V ↦ σ v ≠ τ v) = ∅ :=
          Finset.card_eq_zero.mp hcard
        have heq : σ = τ := by
          funext v
          by_contra hne
          have hv : v ∈ Finset.univ.filter (fun v : V ↦ σ v ≠ τ v) := by simp [hne]
          rw [hemp] at hv
          exact Finset.notMem_empty v hv
        rwa [← heq]
      | succ n ih =>
        intro σ τ hle hcard hσ
        have hne : (Finset.univ.filter fun v : V ↦ σ v ≠ τ v).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨v₀, hv₀⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
        have hτv₀ : τ v₀ = true := by
          have hle₀ := hle v₀
          cases h1 : σ v₀ <;> cases h2 : τ v₀
          · exact (hv₀ (h1.trans h2.symm)).elim
          · rfl
          · rw [h1, h2] at hle₀
            exact absurd (hle₀ rfl) (by decide)
          · rfl
        let σ' := Function.update σ v₀ true
        have hle' : σ' ≤ τ := by
          intro v
          by_cases hv : v = v₀
          · subst hv
            simp [σ', hτv₀]
          · simp [σ', hv, hle v]
        have hsub : (Finset.univ.filter fun v : V ↦ σ' v ≠ τ v) =
            (Finset.univ.filter fun v : V ↦ σ v ≠ τ v).erase v₀ := by
          ext v
          by_cases hv : v = v₀
          · subst hv
            simp [σ', hτv₀]
          · simp [σ', hv]
        have hcard' : (Finset.univ.filter fun v : V ↦ σ' v ≠ τ v).card = n := by
          rw [hsub, Finset.card_erase_of_mem (by simp [hv₀]), hcard]
          omega
        exact ih σ' τ hle' hcard' (hmono σ σ' v₀ (fun x hx ↦ by simp [σ', hx]) (by simp [σ']) hσ)
    exact hstep _ σ τ hστ rfl hσ
  · intro hup σ τ v hother hv hσ
    apply hup _ hσ
    intro x
    by_cases hx : x = v
    · subst hx
      simp [hv]
    · rw [hother x hx]

/-- Syntactic negation-free propositional formulas (allowing `⊥` and `⊤`, `main.tex:197`). -/
inductive IsNegFree : Proposition V → Prop
  | atom (v : V) : IsNegFree (.atom v)
  | falsum : IsNegFree .falsum
  | verum : IsNegFree Proposition.verum
  | and {φ ψ : Proposition V} : IsNegFree φ → IsNegFree ψ → IsNegFree (.and φ ψ)
  | or {φ ψ : Proposition V} : IsNegFree φ → IsNegFree ψ → IsNegFree (.or φ ψ)

/-- Syntactic positive propositional formulas (built from `⊤`, atoms, `∧`, and `∨`, with no
`⊥` or negation). -/
inductive IsPosFormula : Proposition V → Prop
  | atom (v : V) : IsPosFormula (.atom v)
  | verum : IsPosFormula Proposition.verum
  | and {φ ψ : Proposition V} : IsPosFormula φ → IsPosFormula ψ → IsPosFormula (.and φ ψ)
  | or {φ ψ : Proposition V} : IsPosFormula φ → IsPosFormula ψ → IsPosFormula (.or φ ψ)

/-- Every positive formula is negation-free. -/
theorem IsPosFormula.isNegFree {φ : Proposition V} (h : IsPosFormula φ) : IsNegFree φ := by
  induction h with
  | atom v => exact .atom v
  | verum => exact .verum
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

/-- Every negation-free formula is semantically monotone. -/
theorem IsNegFree.isMonotone {φ : Proposition V} (h : IsNegFree φ) : IsMonotone φ := by
  intro σ τ v hother hv hσ
  induction h with
  | atom x =>
    simp only [Proposition.eval_atom_bool] at hσ ⊢
    by_cases hx : x = v
    · subst hx
      exact hv
    · rw [hother x hx, hσ]
  | falsum => simp at hσ
  | verum =>
    simp [Proposition.eval]
  | and _ _ ih₁ ih₂ =>
    simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hσ ⊢
    exact ⟨ih₁ hσ.1, ih₂ hσ.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [Proposition.eval_or_bool, Bool.or_eq_true] at hσ ⊢
    exact hσ.elim (fun h₁ ↦ Or.inl (ih₁ h₁)) (fun h₂ ↦ Or.inr (ih₂ h₂))

/-- Conjunction over a list of propositional formulas. -/
def propConj : List (Proposition V) → Proposition V
  | [] => Proposition.verum
  | φ :: l => .and φ (propConj l)

/-- Disjunction over a list of propositional formulas. -/
def propDisj : List (Proposition V) → Proposition V
  | [] => .falsum
  | φ :: l => .or φ (propDisj l)

/-- Nonempty disjunction over a nonempty list of propositional formulas (avoids `⊥`). -/
def propDisjNonempty : (l : List (Proposition V)) → l ≠ [] → Proposition V
  | [φ], _ => φ
  | φ :: ψ :: l, _ => .or φ (propDisjNonempty (ψ :: l) (List.cons_ne_nil _ _))

@[simp]
theorem eval_propConj_bool (l : List (Proposition V)) (σ : V → Bool) :
    (propConj l).eval σ = true ↔ ∀ φ ∈ l, φ.eval σ = true := by
  induction l with
  | nil => simp [propConj, Proposition.eval]
  | cons φ l ih => simp [propConj, ih]

@[simp]
theorem eval_propDisj_bool (l : List (Proposition V)) (σ : V → Bool) :
    (propDisj l).eval σ = true ↔ ∃ φ ∈ l, φ.eval σ = true := by
  induction l with
  | nil => simp [propDisj]
  | cons φ l ih => simp [propDisj, ih]

theorem eval_propDisjNonempty_bool (l : List (Proposition V)) (hl : l ≠ []) (σ : V → Bool) :
    (propDisjNonempty l hl).eval σ = true ↔ ∃ φ ∈ l, φ.eval σ = true := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons φ rest ih =>
    cases rest with
    | nil => simp [propDisjNonempty]
    | cons ψ rest' =>
      simp only [propDisjNonempty, Proposition.eval_or_bool, Bool.or_eq_true,
        ih (List.cons_ne_nil _ _), List.mem_cons]
      constructor
      · rintro (h | ⟨χ, hχ, hsat⟩)
        · exact ⟨φ, Or.inl rfl, h⟩
        · exact ⟨χ, Or.inr hχ, hsat⟩
      · rintro ⟨χ, rfl | hχ, hsat⟩
        · exact Or.inl hsat
        · exact Or.inr ⟨χ, hχ, hsat⟩

theorem isPosFormula_propConj {l : List (Proposition V)} (hl : ∀ φ ∈ l, IsPosFormula φ) :
    IsPosFormula (propConj l) := by
  induction l with
  | nil => exact .verum
  | cons φ l ih =>
    exact .and (hl φ (List.mem_cons_self ..)) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))

theorem isPosFormula_propDisjNonempty {l : List (Proposition V)} (hl : l ≠ [])
    (hpos : ∀ φ ∈ l, IsPosFormula φ) :
    IsPosFormula (propDisjNonempty l hl) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons φ rest ih =>
    cases rest with
    | nil => exact hpos φ (List.mem_cons_self ..)
    | cons ψ rest' =>
      exact .or (hpos φ (List.mem_cons_self ..))
        (ih (List.cons_ne_nil _ _) fun χ hχ ↦ hpos χ (List.mem_cons_of_mem _ hχ))

/-- Positive DNF formula realizing any upward-closed set `U ⊆ (V → Bool)`. -/
private noncomputable def posDNFOfUpper [Finite V] (U : Set (V → Bool)) : Proposition V := by
  classical
  let := Fintype.ofFinite V
  exact propDisj ((U.toFinite.toFinset.toList).map fun σ ↦
    propConj ((Finset.univ.filter fun v : V ↦ σ v = true).toList.map Proposition.atom))

/-- Nonempty positive DNF formula (using no `⊥`) realizing any nonempty upward-closed set `U`. -/
private noncomputable def posFormulaOfUpper [Finite V] {U : Set (V → Bool)} (hU : U.Nonempty) :
    Proposition V := by
  classical
  let := Fintype.ofFinite V
  let terms := (U.toFinite.toFinset.toList).map fun σ ↦
    propConj ((Finset.univ.filter fun v : V ↦ σ v = true).toList.map Proposition.atom)
  have hne : terms ≠ [] := by
    obtain ⟨σ, hσ⟩ := hU
    intro hemp
    have hmem : σ ∈ U.toFinite.toFinset.toList := by
      simp [hσ]
    have hterm :
        propConj ((Finset.univ.filter fun v : V ↦ σ v = true).toList.map Proposition.atom) ∈
          terms := List.mem_map_of_mem hmem
    rw [hemp] at hterm
    exact List.not_mem_nil hterm
  exact propDisjNonempty terms hne

private theorem isPosFormula_posFormulaOfUpper [Finite V] {U : Set (V → Bool)} (hU : U.Nonempty) :
    IsPosFormula (posFormulaOfUpper hU) := by
  classical
  unfold posFormulaOfUpper
  apply isPosFormula_propDisjNonempty
  intro φ hφ
  rw [List.mem_map] at hφ
  obtain ⟨σ, _, rfl⟩ := hφ
  apply isPosFormula_propConj
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨v, _, rfl⟩ := hψ
  exact .atom v

private theorem satSet_posFormulaOfUpper [Finite V] {U : Set (V → Bool)}
    (hup : IsUpperSet U) (hU : U.Nonempty) :
    satSet (posFormulaOfUpper hU) = U := by
  classical
  let := Fintype.ofFinite V
  ext τ
  simp only [mem_satSet, posFormulaOfUpper, eval_propDisjNonempty_bool, List.mem_map]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hsat⟩
    rw [eval_propConj_bool] at hsat
    have hσU : σ ∈ U := by simpa using hσ
    apply hup _ hσU
    intro v
    cases hσv : σ v with
    | false => simp
    | true =>
      have hv : Proposition.atom v ∈
          (Finset.univ.filter fun x : V ↦ σ x = true).toList.map Proposition.atom :=
        List.mem_map_of_mem (by simp [hσv])
      have hτv : τ v = true := by simpa using hsat _ hv
      simp [hτv]
  · intro hτ
    refine ⟨_, ⟨τ, by simp [hτ], rfl⟩, ?_⟩
    rw [eval_propConj_bool]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨v, hv, rfl⟩ := hφ
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simpa using hv

private theorem isNegFree_posDNFOfUpper [Finite V] (U : Set (V → Bool)) :
    IsNegFree (posDNFOfUpper U) := by
  classical
  unfold posDNFOfUpper
  have haux : ∀ l : List (Proposition V), (∀ φ ∈ l, IsNegFree φ) → IsNegFree (propDisj l) := by
    intro l hl
    induction l with
    | nil => exact .falsum
    | cons φ l ih =>
      exact .or (hl φ (List.mem_cons_self ..)) (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))
  apply haux
  intro φ hφ
  rw [List.mem_map] at hφ
  obtain ⟨σ, _, rfl⟩ := hφ
  apply IsPosFormula.isNegFree
  apply isPosFormula_propConj
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨v, _, rfl⟩ := hψ
  exact .atom v

private theorem satSet_posDNFOfUpper [Finite V] {U : Set (V → Bool)} (hup : IsUpperSet U) :
    satSet (posDNFOfUpper U) = U := by
  classical
  let := Fintype.ofFinite V
  ext τ
  simp only [mem_satSet, posDNFOfUpper, eval_propDisj_bool, List.mem_map]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hsat⟩
    rw [eval_propConj_bool] at hsat
    have hσU : σ ∈ U := by simpa using hσ
    apply hup _ hσU
    intro v
    cases hσv : σ v with
    | false => simp
    | true =>
      have hv : Proposition.atom v ∈
          (Finset.univ.filter fun x : V ↦ σ x = true).toList.map Proposition.atom :=
        List.mem_map_of_mem (by simp [hσv])
      have hτv : τ v = true := by simpa using hsat _ hv
      simp [hτv]
  · intro hτ
    refine ⟨_, ⟨τ, by simp [hτ], rfl⟩, ?_⟩
    rw [eval_propConj_bool]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨v, hv, rfl⟩ := hφ
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simpa using hv

/-- Characterization of monotone propositional formulas (`main.tex:197`): over a finite set of
variables, a formula is monotone if and only if it is equivalent to a negation-free formula. -/
theorem isMonotone_iff_exists_isNegFree [Finite V] {φ : Proposition V} :
    IsMonotone φ ↔ ∃ ψ : Proposition V, IsNegFree ψ ∧ PropEquiv φ ψ := by
  constructor
  · intro hmono
    have hup : IsUpperSet (satSet φ) := isMonotone_iff_isUpperSet.mp hmono
    refine ⟨posDNFOfUpper (satSet φ), isNegFree_posDNFOfUpper _, ?_⟩
    rw [propEquiv_iff_satSet_eq, satSet_posDNFOfUpper hup]
  · rintro ⟨ψ, hneg, heq⟩
    intro σ τ v hother hv hσ
    rw [heq] at hσ ⊢
    exact hneg.isMonotone σ τ v hother hv hσ

/-! ### Claim 4 and Proposition 3 (Hausdorff iterated-difference normal form) -/

/-- **Claim 4** (`main.tex:224-227`) in general well-founded poset form: for any nonempty subset
`X` of a well-founded partial order `α`, `↑(↑X \ X) ⊂ ↑X`. -/
theorem upperClosure_sdiff_ssubset {α : Type*} [PartialOrder α] [WellFoundedLT α]
    {X : Set α} (hX : X.Nonempty) :
    (upperClosure ((upperClosure X : Set α) \ X) : Set α) ⊂ (upperClosure X : Set α) := by
  have hsub : (upperClosure ((upperClosure X : Set α) \ X) : Set α) ⊆ (upperClosure X : Set α) :=
    upperClosure_min Set.sdiff_subset (upperClosure X).upper
  obtain ⟨x, hx⟩ := exists_minimal_of_wellFoundedLT (· ∈ X) hX
  have hup_erase : IsUpperSet ((upperClosure X : Set α) \ {x}) := by
    intro a b hab ⟨ha_up, hax⟩
    refine ⟨(upperClosure X).upper hab ha_up, fun hbx ↦ hax ?_⟩
    subst hbx
    obtain ⟨y, hyX, hya⟩ := mem_upperClosure.mp ha_up
    have hyx : y ≤ b := le_trans hya hab
    have hxy : b ≤ y := hx.le_of_le hyX hyx
    exact le_antisymm hab (le_trans hxy hya)
  have hdiff_sub : (upperClosure X : Set α) \ X ⊆ (upperClosure X : Set α) \ {x} :=
    Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hx.prop)
  have hcl_sub :
      (upperClosure ((upperClosure X : Set α) \ X) : Set α) ⊆ (upperClosure X : Set α) \ {x} :=
    upperClosure_min hdiff_sub hup_erase
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  have hx_in : x ∈ (upperClosure X : Set α) := subset_upperClosure hx.prop
  rw [← heq] at hx_in
  exact (hcl_sub hx_in).2 rfl

/-- **Claim 4** (`main.tex:224-227`) specialized to bit strings `Fin k → Bool`: if `X ≠ ∅`, then
`↑(↑X \ X) ⊂ ↑X`. -/
theorem upperClosure_sdiff_ssubset_bitstring {k : ℕ} {X : Set (Fin k → Bool)} (hX : X.Nonempty) :
    (upperClosure ((upperClosure X : Set (Fin k → Bool)) \ X) : Set (Fin k → Bool)) ⊂
      (upperClosure X : Set (Fin k → Bool)) :=
  upperClosure_sdiff_ssubset hX

/-- Difference connective `φ - ψ := φ ∧ ¬ ψ` (`main.tex:202`). -/
def propDiff (φ ψ : Proposition V) : Proposition V :=
  .and φ ψ.neg

/-- Evaluating `propDiff φ ψ` in `Language A` yields set difference `φ.eval f \ ψ.eval f`. -/
theorem eval_propDiff_language {A : Type*} (φ ψ : Proposition V) (f : V → Language A) :
    (propDiff φ ψ).eval f = φ.eval f \ ψ.eval f := by
  change φ.eval f ⊓ (ψ.eval f ⇨ ⊥) = _
  rw [himp_bot, sdiff_eq]

@[simp]
theorem satSet_propDiff (φ ψ : Proposition V) :
    satSet (propDiff φ ψ) = satSet φ \ satSet ψ := by
  ext σ
  simp only [mem_satSet, propDiff, Proposition.eval_and_bool, Bool.and_eq_true, Set.mem_sdiff]
  have hneg : ψ.neg.eval σ = !ψ.eval σ := by
    change ψ.eval σ ⇨ false = !ψ.eval σ
    cases ψ.eval σ <;> rfl
  rw [hneg]
  cases ψ.eval σ <;> simp

/-- Normal-form propositional formulas (Section 4, `main.tex:198-201`): every monotone formula is
in normal form, and if `φ` is monotone and `ψ` is in normal form then `φ ∧ ¬ ψ` is in normal
form. -/
inductive IsNormalForm : Proposition V → Prop
  | monotone {φ : Proposition V} : IsMonotone φ → IsNormalForm φ
  | diff {φ ψ : Proposition V} : IsMonotone φ → IsNormalForm ψ → IsNormalForm (propDiff φ ψ)

/-- Iterated right-nested difference of a list of propositional formulas:
`[] ↦ ⊥`, `[φ] ↦ φ`, `φ :: rest ↦ φ - iterDiffProp rest`. -/
def iterDiffProp : List (Proposition V) → Proposition V
  | [] => .falsum
  | [φ] => φ
  | φ :: ψ :: rest => propDiff φ (iterDiffProp (ψ :: rest))

@[simp]
theorem iterDiffProp_nil : iterDiffProp ([] : List (Proposition V)) = .falsum := by rfl

@[simp]
theorem iterDiffProp_singleton (φ : Proposition V) : iterDiffProp [φ] = φ := by rfl

@[simp]
theorem iterDiffProp_cons_cons (φ ψ : Proposition V) (rest : List (Proposition V)) :
    iterDiffProp (φ :: ψ :: rest) = propDiff φ (iterDiffProp (ψ :: rest)) := by rfl

/-- Every nonempty list of monotone formulas yields a normal-form formula under `iterDiffProp`. -/
theorem isNormalForm_iterDiffProp {l : List (Proposition V)} (hl : l ≠ [])
    (hmono : ∀ φ ∈ l, IsMonotone φ) :
    IsNormalForm (iterDiffProp l) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons φ rest ih =>
    cases rest with
    | nil => exact .monotone (hmono φ (List.mem_cons_self ..))
    | cons ψ rest' =>
      exact .diff (hmono φ (List.mem_cons_self ..))
        (ih (List.cons_ne_nil _ _) fun χ hχ ↦ hmono χ (List.mem_cons_of_mem _ hχ))

/-- Every satisfiable subset `X ⊆ (V → Bool)` (for finite `V`) is the satisfying set of an
iterated difference of nonempty positive formulas (`IsPosFormula`). -/
theorem exists_iterDiff_posFormula_of_nonempty [Finite V] {X : Set (V → Bool)}
    (hX : X.Nonempty) :
    ∃ l : List (Proposition V), l ≠ [] ∧ (∀ φ ∈ l, IsPosFormula φ) ∧
      satSet (iterDiffProp l) = X := by
  have hmain : ∀ (n : ℕ) (X : Set (V → Bool)),
      X.Nonempty → (upperClosure X : Set (V → Bool)).ncard ≤ n →
      ∃ l : List (Proposition V), l ≠ [] ∧ (∀ φ ∈ l, IsPosFormula φ) ∧
        satSet (iterDiffProp l) = X := by
    intro n
    induction n with
    | zero =>
      intro X hX hcard
      have hup_ne : (upperClosure X : Set (V → Bool)).Nonempty := hX.mono subset_upperClosure
      have hpos : 0 < (upperClosure X : Set (V → Bool)).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr hup_ne
      omega
    | succ n ih =>
      intro X hX hcard
      let U : Set (V → Bool) := (upperClosure X : Set (V → Bool))
      have hU_ne : U.Nonempty := hX.mono subset_upperClosure
      by_cases hUX : U = X
      · refine ⟨[posFormulaOfUpper hU_ne], List.cons_ne_nil _ _, ?_, ?_⟩
        · intro φ hφ
          simp only [List.mem_singleton] at hφ
          subst hφ
          exact isPosFormula_posFormulaOfUpper hU_ne
        · change satSet (posFormulaOfUpper hU_ne) = X
          rw [satSet_posFormulaOfUpper (upperClosure X).upper hU_ne]
          exact hUX
      · have hX'_ne : (U \ X).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hUX (Set.Subset.antisymm hemp subset_upperClosure)
        have hss : (upperClosure (U \ X) : Set (V → Bool)) ⊂ U :=
          upperClosure_sdiff_ssubset hX
        have hlt : (upperClosure (U \ X) : Set (V → Bool)).ncard < U.ncard :=
          Set.ncard_lt_ncard hss (Set.toFinite U)
        have hUcard : U.ncard ≤ n + 1 := hcard
        obtain ⟨l', hl'_ne, hl'_pos, hl'_sat⟩ := ih (U \ X) hX'_ne (by omega)
        refine ⟨posFormulaOfUpper hU_ne :: l', List.cons_ne_nil _ _, ?_, ?_⟩
        · intro φ hφ
          rcases List.mem_cons.mp hφ with rfl | hmem
          · exact isPosFormula_posFormulaOfUpper hU_ne
          · exact hl'_pos φ hmem
        · cases l' with
          | nil => exact (hl'_ne rfl).elim
          | cons ψ rest =>
            simp only [iterDiffProp, satSet_propDiff,
              satSet_posFormulaOfUpper (upperClosure X).upper hU_ne, hl'_sat]
            ext σ
            simp only [Set.mem_sdiff, not_and, Classical.not_not]
            exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun h ↦ ⟨subset_upperClosure h, fun _ ↦ h⟩⟩
  exact hmain _ X hX le_rfl

/-- **Proposition 3** (`\label{proposition.normalform}`, `main.tex:205-207`): every propositional
formula over a finite set of variables is equivalent to a formula in normal form. -/
theorem proposition_normal_form [Finite V] (φ : Proposition V) :
    ∃ ψ : Proposition V, IsNormalForm ψ ∧ PropEquiv φ ψ := by
  by_cases hne : (satSet φ).Nonempty
  · obtain ⟨l, hl_ne, hl_pos, hsat⟩ := exists_iterDiff_posFormula_of_nonempty hne
    refine ⟨iterDiffProp l, isNormalForm_iterDiffProp hl_ne fun χ hχ ↦
      (hl_pos χ hχ).isNegFree.isMonotone, ?_⟩
    rw [propEquiv_iff_satSet_eq, hsat]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨.falsum, .monotone IsNegFree.falsum.isMonotone, ?_⟩
    rw [propEquiv_iff_satSet_eq, hne]
    ext σ
    simp [satSet]

/-! ### Section 4 Example (`main.tex:237-245`) and counterexample to the swapped display -/

/-- The example propositional formula `φ` on 3 variables `p, q, r` (`Fin 3`) from Section 4
(`main.tex:237-238`): `(p ∧ ¬ q ∧ r) ∨ (¬ p ∧ q ∧ ¬ r) ∨ (p ∧ q ∧ r)`. -/
def examplePhi : Proposition (Fin 3) :=
  let p : Proposition (Fin 3) := .atom 0
  let q : Proposition (Fin 3) := .atom 1
  let r : Proposition (Fin 3) := .atom 2
  .or (.or (.and p (.and q.neg r)) (.and p.neg (.and q r.neg))) (.and p (.and q r))

/-- The monotone formula `q ∨ (p ∧ r)` equal to `↑φ` (`main.tex:240`). -/
def exampleUpperPhi : Proposition (Fin 3) :=
  .or (.atom 1) (.and (.atom 0) (.atom 2))

/-- The monotone formula `q ∧ (p ∨ r)` equal to `↑φ'` (`main.tex:242`). -/
def exampleUpperPhiPrime : Proposition (Fin 3) :=
  .and (.atom 1) (.or (.atom 0) (.atom 2))

/-- The monotone formula `p ∧ q ∧ r` equal to `↑φ' - φ'` (`main.tex:243`). -/
def exampleAllThree : Proposition (Fin 3) :=
  .and (.atom 0) (.and (.atom 1) (.atom 2))

/-- The corrected normal form `(q ∨ (p ∧ r)) - ((q ∧ (p ∨ r)) - (p ∧ q ∧ r))` for `examplePhi`. -/
def exampleCorrectedNormalForm : Proposition (Fin 3) :=
  propDiff exampleUpperPhi (propDiff exampleUpperPhiPrime exampleAllThree)

/-- The formula literally printed on `main.tex:245`, where the first two monotone terms are
swapped: `(q ∧ (p ∨ r)) - ((q ∨ (p ∧ r)) - (p ∧ q ∧ r))`. -/
def examplePrintedFormula : Proposition (Fin 3) :=
  propDiff exampleUpperPhiPrime (propDiff exampleUpperPhi exampleAllThree)

/-- Helper deciding Boolean assignments on `Fin 3` by exhaustive case analysis. -/
private theorem forall_fin3_bool {P : (Fin 3 → Bool) → Prop}
    (h : ∀ b0 b1 b2 : Bool, P ![b0, b1, b2]) (σ : Fin 3 → Bool) : P σ := by
  have heq : σ = ![σ 0, σ 1, σ 2] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h (σ 0) (σ 1) (σ 2)

/-- Verification of the satisfying assignments `{101, 010, 111}` of `examplePhi`
(`main.tex:237-238`). -/
theorem examplePhi_satSet :
    satSet examplePhi = {![true, false, true], ![false, true, false], ![true, true, true]} := by
  ext σ
  revert σ
  refine forall_fin3_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp [satSet, examplePhi, Proposition.eval_or_bool, Proposition.eval_and_bool,
      Proposition.eval_atom_bool]

/-- Verification that `↑φ = q ∨ (p ∧ r)` (`main.tex:240`). -/
theorem example_upper_phi :
    (upperClosure (satSet examplePhi) : Set (Fin 3 → Bool)) = satSet exampleUpperPhi := by
  ext σ
  revert σ
  refine forall_fin3_bool fun b0 b1 b2 ↦ ?_
  change (∃ τ ∈ satSet examplePhi, τ ≤ ![b0, b1, b2]) ↔
    exampleUpperPhi.eval ![b0, b1, b2] = true
  rw [examplePhi_satSet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    exampleUpperPhi, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Verification that `↑φ' = q ∧ (p ∨ r)` where `φ' = ↑φ \ φ` (`main.tex:241-242`). -/
theorem example_upper_phi_prime :
    (upperClosure ((upperClosure (satSet examplePhi) : Set (Fin 3 → Bool)) \ satSet examplePhi) :
      Set (Fin 3 → Bool)) = satSet exampleUpperPhiPrime := by
  rw [example_upper_phi]
  have hdiff : satSet exampleUpperPhi \ satSet examplePhi =
      {![true, true, false], ![false, true, true]} := by
    ext σ
    revert σ
    refine forall_fin3_bool fun b0 b1 b2 ↦ ?_
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp [satSet, exampleUpperPhi, examplePhi, Proposition.eval_or_bool,
        Proposition.eval_and_bool, Proposition.eval_atom_bool]
  rw [hdiff]
  ext σ
  revert σ
  refine forall_fin3_bool fun b0 b1 b2 ↦ ?_
  change (∃ τ ∈ ({![true, true, false], ![false, true, true]} : Set (Fin 3 → Bool)),
      τ ≤ ![b0, b1, b2]) ↔
    exampleUpperPhiPrime.eval ![b0, b1, b2] = true
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    exampleUpperPhiPrime, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Verification that the corrected normal form
`(q ∨ (p ∧ r)) - ((q ∧ (p ∨ r)) - (p ∧ q ∧ r))` is in normal form and equivalent to `examplePhi`.
-/
theorem example_corrected_normal_form :
    IsNormalForm exampleCorrectedNormalForm ∧ PropEquiv examplePhi exampleCorrectedNormalForm := by
  refine ⟨.diff (IsNegFree.or (.atom 1) (.and (.atom 0) (.atom 2))).isMonotone
      (.diff (IsNegFree.and (.atom 1) (.or (.atom 0) (.atom 2))).isMonotone
        (.monotone (IsNegFree.and (.atom 0) (.and (.atom 1) (.atom 2))).isMonotone)), ?_⟩
  intro σ
  revert σ
  refine forall_fin3_bool fun b0 b1 b2 ↦ ?_
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- Counterexample to the swapped display on `main.tex:245`: the printed formula
`(q ∧ (p ∨ r)) - ((q ∨ (p ∧ r)) - (p ∧ q ∧ r))` evaluates to `false` on `101`, whereas
`examplePhi` evaluates to `true` on `101`. -/
theorem example_printed_formula_not_equiv :
    ¬ PropEquiv examplePhi examplePrintedFormula := by
  intro heq
  have h101 := heq ![true, false, true]
  simp [examplePhi, examplePrintedFormula, propDiff, exampleUpperPhi, exampleUpperPhiPrime,
    exampleAllThree, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_atom_bool] at h101

end Papers.arxiv_2208_10480
