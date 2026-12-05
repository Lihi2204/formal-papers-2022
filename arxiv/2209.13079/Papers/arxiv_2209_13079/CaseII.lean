module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, Yang Song, Satoshi Tojo, "On
   Three-Valued Modal Logics: from a Four-Valued Perspective", arXiv:2209.13079 (v1),
   https://arxiv.org/abs/2209.13079v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.WeakKleene.Completeness
public import Papers.arxiv_2209_13079.Defs

import Mathlib.Order.Zorn

/-!
# Case II (Epistemic) Three-Valued Modal Logic: Natural Deduction and Strong Completeness

Natural deduction proof system, syntactic compactness, Zorn–Lindenbaum extension, canonical
Kripke Model--II verification, simultaneous Truth Lemma, soundness and strong completeness, and
separation witnesses for Case II epistemic-temporal three-valued modal Weak Kleene logic
($\mathsf{S3VML\text{--}II}$) over `P : Type u` under standard Lean axioms:
- Natural deduction `DerivesII` ($\mathsf{S3VML\text{--}II}$), boxed-definedness necessitation
  (`boxI1`, `DerivesII.boxI1_union`), definedness persistence (`boxI2`), modal definedness
  (`notBoxI`, `notBoxE`), propositional lifting (`DerivesII.of_weakKleene`), syntactic
  compactness (`derivesII_iff_exists_finset`), consistency and maximal consistent sets
  (`IsInconsistentII`, `IsConsistentII`, `IsMCSII`), and Zorn–Lindenbaum extension
  (`exists_isMCSII_superset`, `exists_isMCSII_superset_not_mem`).
- Soundness (`DerivesII.satisfiesII`, `DerivesII.entailsII`), canonical persistent Kripke Model--II
  (`CanonicalWorldII`, `canonicalRelII`, `canonicalValII`, `isModelII_canonicalValII`), Truth
  Lemma and strong completeness (`evalII_canonicalValII_eq_trueVal_iff_and_neg`,
  `satisfiesII_canonicalValII_iff`, `derivesII_of_entailsII`, `derivesII_iff_entailsII`), and
  emptiness (`not_derivesII_empty`, `isConsistentII_empty`, `isMCSII_empty`).
- Separation and Model--II growth witnesses (`derivesII_box_or_neg_of_or_neg`,
  `not_derivesII_box_of_box_contradiction`, `not_derivesII_self_of_box`,
  `exists_nontrivial_isModelII_growth`).

## Main declarations

- `ModalWeakKleeneFormula.DerivesII`, `ModalWeakKleeneFormula.DerivesII.boxI1_union`,
  `ModalWeakKleeneFormula.DerivesII.of_weakKleene`,
  `ModalWeakKleeneFormula.derivesII_iff_exists_finset`,
  `ModalWeakKleeneFormula.IsConsistentII`, `ModalWeakKleeneFormula.IsMCSII`,
  `ModalWeakKleeneFormula.exists_isMCSII_superset`.
- `ModalWeakKleeneFormula.DerivesII.satisfiesII`, `ModalWeakKleeneFormula.DerivesII.entailsII`,
  `ModalWeakKleeneFormula.CanonicalWorldII`, `ModalWeakKleeneFormula.canonicalRelII`,
  `ModalWeakKleeneFormula.canonicalValII`, `ModalWeakKleeneFormula.isModelII_canonicalValII`.
- `ModalWeakKleeneFormula.evalII_canonicalValII_eq_trueVal_iff_and_neg`,
  `ModalWeakKleeneFormula.satisfiesII_canonicalValII_iff`,
  `ModalWeakKleeneFormula.derivesII_of_entailsII`,
  `ModalWeakKleeneFormula.derivesII_iff_entailsII`, `ModalWeakKleeneFormula.not_derivesII_empty`,
  `ModalWeakKleeneFormula.isMCSII_empty`.
- `ModalWeakKleeneFormula.derivesII_box_or_neg_of_or_neg`,
  `ModalWeakKleeneFormula.not_derivesII_box_of_box_contradiction`,
  `ModalWeakKleeneFormula.not_derivesII_self_of_box`,
  `ModalWeakKleeneFormula.exists_nontrivial_isModelII_growth`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec.caseII}`, `\label{def.semII}`: `DerivesII`, `DerivesII.boxI1_union`,
  `DerivesII.of_weakKleene`, `derivesII_iff_exists_finset`, `IsInconsistentII`, `IsConsistentII`,
  `IsMCSII`, `exists_isMCSII_superset`, `exists_isMCSII_superset_not_mem`,
  `derivesII_box_or_neg_of_or_neg`, `not_derivesII_box_of_box_contradiction`,
  `not_derivesII_self_of_box`, `exists_nontrivial_isModelII_growth`.
- `\label{th.soundII}`: `DerivesII.satisfiesII`, `DerivesII.entailsII`.
- `\label{th.compII}`: `CanonicalWorldII`, `canonicalRelII`, `canonicalValII`,
  `isModelII_canonicalValII`, `evalII_canonicalValII_eq_trueVal_iff_and_neg`,
  `satisfiesII_canonicalValII_iff`, `derivesII_of_entailsII`, `derivesII_iff_entailsII`,
  `entailsII_iff_exists_finset`, `not_derivesII_empty`, `isConsistentII_empty`, `isMCSII_empty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13079

universe u w

namespace ModalWeakKleeneFormula
variable {P : Type u}

/-! ### Private Combinators for Finite Premise Tracking and Zorn Chains -/

section PrivateCombinators
private abbrev MForm (Q : Type u) := ModalWeakKleeneFormula Q
private lemma coe_erase_subset_of_subset_insert {α : Type*} [DecidableEq α]
    {T : Finset α} {Γ : Set α} {H : α} (h : (↑T : Set α) ⊆ insert H Γ) :
    (↑(T.erase H) : Set α) ⊆ Γ := fun _ hx ↦
  let ⟨hne, hxT⟩ := Finset.mem_erase.mp hx; (Set.mem_insert_iff.mp (h hxT)).resolve_left hne
private lemma coe_subset_insert_of_erase_subset {α : Type*} [DecidableEq α]
    {T Γ₀ : Finset α} {H : α} (h : (↑(T.erase H) : Set α) ⊆ (↑Γ₀ : Set α)) :
    (↑T : Set α) ⊆ insert H (↑Γ₀ : Set α) := fun x hx ↦
  (eq_or_ne x H).elim (fun hEq ↦ hEq ▸ Set.mem_insert x _) fun hxH ↦
    Set.mem_insert_of_mem H (h (Finset.mem_erase.mpr ⟨hxH, hx⟩))
private lemma finset_of_binary (D : Set (MForm P) → MForm P → Prop)
    (hmono : ∀ {Γ Δ A}, Γ ⊆ Δ → D Γ A → D Δ A) {Γ : Set (MForm P)} {A B C : MForm P}
    (hrule : ∀ {Γ₀}, D Γ₀ A → D Γ₀ B → D Γ₀ C)
    (ih₁ : ∃ Γ₁ : Finset (MForm P), (↑Γ₁ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₁) A)
    (ih₂ : ∃ Γ₂ : Finset (MForm P), (↑Γ₂ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₂) B) :
    ∃ Γ₀ : Finset (MForm P), (↑Γ₀ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₀) C := by classical
  rcases ih₁ with ⟨Γ₁, h₁, d₁⟩; rcases ih₂ with ⟨Γ₂, h₂, d₂⟩
  exact ⟨Γ₁ ∪ Γ₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
    hrule (hmono (by rw [Finset.coe_union]; exact Set.subset_union_left) d₁)
      (hmono (by rw [Finset.coe_union]; exact Set.subset_union_right) d₂)⟩
private lemma finset_of_subst (D : Set (MForm P) → MForm P → Prop)
    (hsubst : ∀ {Γ Δ B}, D Δ B → (∀ C, C ∈ Δ → D Γ C) → D Γ B)
    (hmono : ∀ {Γ Δ A}, Γ ⊆ Δ → D Γ A → D Δ A) {Γ Δ : Set (MForm P)} {B : MForm P}
    (ihΔ : ∃ Δ₀ : Finset (MForm P), (↑Δ₀ : Set (MForm P)) ⊆ Δ ∧ D (↑Δ₀) B)
    (ihΓ : ∀ C, C ∈ Δ → ∃ Γ₀ : Finset (MForm P), (↑Γ₀ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₀) C) :
    ∃ Γ₀ : Finset (MForm P), (↑Γ₀ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₀) B := by classical
  rcases ihΔ with ⟨Δ₀, hΔ₀, dΔ₀⟩
  let f (x : {C // C ∈ Δ₀}) : Finset (MForm P) := Classical.choose (ihΓ x.1 (hΔ₀ x.2))
  have hf (x : {C // C ∈ Δ₀}) : (↑(f x) : Set (MForm P)) ⊆ Γ ∧ D (↑(f x)) x.1 :=
    Classical.choose_spec (ihΓ x.1 (hΔ₀ x.2))
  refine ⟨Δ₀.attach.biUnion f, ?_, hsubst dΔ₀ fun C hC ↦ ?_⟩
  · intro y hy
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨x, _, hyx⟩; exact (hf x).1 hyx
  · have hC₀ : C ∈ Δ₀ := Finset.mem_coe.mp hC
    exact hmono (fun y hy ↦ Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨⟨C, hC₀⟩, Finset.mem_attach _ _, hy⟩)) (hf ⟨C, hC₀⟩).2
private lemma finset_of_orE (D : Set (MForm P) → MForm P → Prop)
    (horE : ∀ {Γ} {A B C : MForm P}, D Γ (A.or B) → D (insert (A.and B) Γ) C →
      D (insert (A.and B.neg) Γ) C → D (insert (A.neg.and B) Γ) C → D Γ C)
    (hmono : ∀ {Γ Δ A}, Γ ⊆ Δ → D Γ A → D Δ A) {Γ : Set (MForm P)} {A B C : MForm P}
    (ih₀ : ∃ T : Finset (MForm P), (↑T : Set (MForm P)) ⊆ Γ ∧ D (↑T) (A.or B))
    (ih₁ : ∃ T : Finset (MForm P), (↑T : Set (MForm P)) ⊆ insert (A.and B) Γ ∧ D (↑T) C)
    (ih₂ : ∃ T : Finset (MForm P), (↑T : Set (MForm P)) ⊆ insert (A.and B.neg) Γ ∧ D (↑T) C)
    (ih₃ : ∃ T : Finset (MForm P), (↑T : Set (MForm P)) ⊆ insert (A.neg.and B) Γ ∧ D (↑T) C) :
    ∃ Γ₀ : Finset (MForm P), (↑Γ₀ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₀) C := by classical
  rcases ih₀ with ⟨T₀, hT₀, d₀⟩; rcases ih₁ with ⟨T₁, hT₁, d₁⟩
  rcases ih₂ with ⟨T₂, hT₂, d₂⟩; rcases ih₃ with ⟨T₃, hT₃, d₃⟩
  let Γ₀ := T₀ ∪ (T₁.erase (A.and B) ∪ (T₂.erase (A.and B.neg) ∪ T₃.erase (A.neg.and B)))
  have hΓ₀ : (↑Γ₀ : Set (MForm P)) ⊆ Γ := by
    change (↑(T₀ ∪ (_ ∪ (_ ∪ _))) : Set (MForm P)) ⊆ Γ; simp only [Finset.coe_union]
    exact Set.union_subset hT₀ (Set.union_subset (coe_erase_subset_of_subset_insert hT₁)
      (Set.union_subset (coe_erase_subset_of_subset_insert hT₂)
        (coe_erase_subset_of_subset_insert hT₃)))
  have hsub₀ : (↑T₀ : Set (MForm P)) ⊆ ↑Γ₀ := Finset.coe_subset.mpr Finset.subset_union_left
  have hsub₁ : (↑(T₁.erase (A.and B)) : Set (MForm P)) ⊆ ↑Γ₀ :=
    Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_right)
  have hsub₂ : (↑(T₂.erase (A.and B.neg)) : Set (MForm P)) ⊆ ↑Γ₀ := Finset.coe_subset.mpr
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hsub₃ : (↑(T₃.erase (A.neg.and B)) : Set (MForm P)) ⊆ ↑Γ₀ := Finset.coe_subset.mpr
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  exact ⟨Γ₀, hΓ₀, horE (hmono hsub₀ d₀) (hmono (coe_subset_insert_of_erase_subset hsub₁) d₁)
    (hmono (coe_subset_insert_of_erase_subset hsub₂) d₂)
    (hmono (coe_subset_insert_of_erase_subset hsub₃) d₃)⟩
private lemma exists_mem_chain_of_finset_subset_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (s : Finset α) (hs : (↑s : Set α) ⊆ ⋃₀ c) :
    ∃ U ∈ c, (↑s : Set α) ⊆ U := by classical
  induction s using Finset.induction_on with
  | empty => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, by simp⟩
  | insert x s _ ih =>
    rcases hs (Finset.mem_insert_self x s) with ⟨U₁, hU₁, hxU₁⟩
    rcases ih ((Finset.coe_subset.mpr (Finset.subset_insert x s)).trans hs) with ⟨U₂, hU₂, hsU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, by
      rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hU₁W hxU₁, hsU₂.trans hU₂W⟩⟩
private lemma zorn_lindenbaum (D : Set (MForm P) → MForm P → Prop)
    (hhyp : ∀ {Γ A}, A ∈ Γ → D Γ A) (hmono : ∀ {Γ Δ A}, Γ ⊆ Δ → D Γ A → D Δ A)
    (hcut : ∀ {Γ A B}, D Γ A → D (insert A Γ) B → D Γ B)
    (horE : ∀ {Γ} {A B C : MForm P}, D Γ (A.or B) → D (insert (A.and B) Γ) C →
      D (insert (A.and B.neg) Γ) C → D (insert (A.neg.and B) Γ) C → D Γ C)
    (hcomp : ∀ {Γ A}, D Γ A → ∃ Γ₀ : Finset (MForm P), (↑Γ₀ : Set (MForm P)) ⊆ Γ ∧ D (↑Γ₀) A)
    {Γ : Set (MForm P)} {A : MForm P} (h : ¬ D Γ A) :
    ∃ Λ : Set (MForm P), Γ ⊆ Λ ∧ ¬ D Λ A ∧ (∀ B, D Λ B → B ∈ Λ) ∧
      (∀ B C : MForm P, B.or C ∈ Λ → B.and C ∈ Λ ∨ B.and C.neg ∈ Λ ∨ B.neg.and C ∈ Λ) := by
  let S : Set (Set (MForm P)) := {Δ | Γ ⊆ Δ ∧ ¬ D Δ A}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hd; rcases hcomp hd with ⟨Γ₀, hΓ₀, hd₀⟩
      rcases exists_mem_chain_of_finset_subset_sUnion hch hne Γ₀ hΓ₀ with ⟨U, hU, hΓ₀U⟩
      exact (hc hU).2 (hmono hΓ₀U hd₀)
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, h⟩ with ⟨Λ, hΓΛ, hmax⟩
  have hnotΛ : ¬ D Λ A := hmax.prop.2
  have hder {H : MForm P} (hH : H ∉ Λ) : D (insert H Λ) A := by
    by_contra hnotH
    exact hH (hmax.le_of_ge ⟨hΓΛ.trans (Set.subset_insert H Λ), hnotH⟩
      (Set.subset_insert H Λ) (Set.mem_insert H Λ))
  refine ⟨Λ, hΓΛ, hnotΛ, fun B hB ↦ ?_, fun B C hor ↦ ?_⟩
  · by_contra hBnot; exact hnotΛ (hcut hB (hder hBnot))
  · by_contra hnone; push Not at hnone; rcases hnone with ⟨h₁, h₂, h₃⟩
    exact hnotΛ (horE (hhyp hor) (hder h₁) (hder h₂) (hder h₃))
end PrivateCombinators

/-! ### Natural Deduction System $\mathsf{S3VML\text{--}II}$, Compactness, and Lindenbaum Lemma -/

/-- Natural deduction proof system $\Gamma \vdash_{\mathtt{II}} A$ ($\mathsf{S3VML\text{--}II}$)
for Case II epistemic three-valued modal Weak Kleene logic, extending Petrukhin's propositional
Weak Kleene rules with epistemic modal necessitation (`boxI1`), definedness persistence (`boxI2`),
and local modal definedness rules (`notBoxI`, `notBoxE`). -/
inductive DerivesII : Set (ModalWeakKleeneFormula P) → ModalWeakKleeneFormula P → Prop where
  /-- Assumption rule: any formula `A ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ A} (h : A ∈ Γ) : DerivesII Γ A
  /-- Simultaneous assumption-grafting (structural cut). -/
  | subst {Γ Δ B} (hΔ : DerivesII Δ B) (hΓ : ∀ C ∈ Δ, DerivesII Γ C) : DerivesII Γ B
  /-- Explosion (`EFQ`): from `A` and `¬A`, derive any formula `B`. -/
  | efq {Γ A B} (h : DerivesII Γ A) (hn : DerivesII Γ A.neg) : DerivesII Γ B
  /-- Double-negation introduction (`¬¬I`): from `A`, derive `¬¬A`. -/
  | notNotI {Γ A} (h : DerivesII Γ A) : DerivesII Γ A.neg.neg
  /-- Double-negation elimination (`¬¬E`): from `¬¬A`, derive `A`. -/
  | notNotE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesII Γ A.neg.neg) : DerivesII Γ A
  /-- First guarded disjunction introduction (`∨I₁`): from `¬A ∧ B`, derive `A ∨ B`. -/
  | orI1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.neg.and B)) :
      DerivesII Γ (A.or B)
  /-- Second guarded disjunction introduction (`∨I₂`): from `A ∧ ¬B`, derive `A ∨ B`. -/
  | orI2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.and B.neg)) :
      DerivesII Γ (A.or B)
  /-- Third guarded disjunction introduction (`∨I₃`): from `A ∧ B`, derive `A ∨ B`. -/
  | orI3 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.and B)) :
      DerivesII Γ (A.or B)
  /-- Three-branch disjunction elimination (`∨E`) discharging `A ∧ B`, `A ∧ ¬B`, and `¬A ∧ B`. -/
  | orE {Γ} {A B C : ModalWeakKleeneFormula P} (hor : DerivesII Γ (A.or B))
      (h₁ : DerivesII (insert (A.and B) Γ) C) (h₂ : DerivesII (insert (A.and B.neg) Γ) C)
      (h₃ : DerivesII (insert (A.neg.and B) Γ) C) : DerivesII Γ C
  /-- Conjunction introduction (`∧I`): from `A` and `B`, derive `A ∧ B`. -/
  | andI {Γ A B} (hA : DerivesII Γ A) (hB : DerivesII Γ B) : DerivesII Γ (A.and B)
  /-- Left conjunction elimination (`∧E₁`): from `A ∧ B`, derive `A`. -/
  | andE1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.and B)) : DerivesII Γ A
  /-- Right conjunction elimination (`∧E₂`): from `A ∧ B`, derive `B`. -/
  | andE2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.and B)) : DerivesII Γ B
  /-- Epistemic modal necessitation (`□I₁`): from `Γ ⊢_II A`, derive
  `insert (A ∨ ¬A) (box '' Γ) ⊢_II □A`. -/
  | boxI1 {Γ A} (h : DerivesII Γ A) : DerivesII (insert (A.or A.neg) (box '' Γ)) A.box
  /-- Epistemic definedness persistence (`□I₂`): from `Γ ⊢_II A ∨ ¬A`, derive
  `Γ ⊢_II □(A ∨ ¬A)`. -/
  | boxI2 {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.or A.neg)) :
      DerivesII Γ ((A.or A.neg).box)
  /-- Negated disjunction introduction (`¬∨I`): from `¬A ∧ ¬B`, derive `¬(A ∨ B)`. -/
  | notOrI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.neg.and B.neg)) :
      DerivesII Γ (A.or B).neg
  /-- Negated disjunction elimination (`¬∨E`): from `¬(A ∨ B)`, derive `¬A ∧ ¬B`. -/
  | notOrE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.or B).neg) :
      DerivesII Γ (A.neg.and B.neg)
  /-- Negated conjunction introduction (`¬∧I`): from `¬A ∨ ¬B`, derive `¬(A ∧ B)`. -/
  | notAndI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.neg.or B.neg)) :
      DerivesII Γ (A.and B).neg
  /-- Negated conjunction elimination (`¬∧E`): from `¬(A ∧ B)`, derive `¬A ∨ ¬B`. -/
  | notAndE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.and B).neg) :
      DerivesII Γ (A.neg.or B.neg)
  /-- Epistemic modal definedness introduction (`¬□I`): from `A ∨ ¬A`, derive `□A ∨ ¬□A`. -/
  | notBoxI {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.or A.neg)) :
      DerivesII Γ (A.box.or A.box.neg)
  /-- Epistemic modal definedness elimination (`¬□E`): from `□A ∨ ¬□A`, derive `A ∨ ¬A`. -/
  | notBoxE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesII Γ (A.box.or A.box.neg)) :
      DerivesII Γ (A.or A.neg)

section DerivesIIMeta
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}

/-- Union-form epistemic modal necessitation matching `{A ∨ ¬A} ∪ {□B | B ∈ Γ} ⊢_II □A`. -/
theorem DerivesII.boxI1_union {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesII Γ A) : DerivesII ({A.or A.neg} ∪ (box '' Γ)) A.box := by
  rw [Set.singleton_union]; exact .boxI1 h

theorem DerivesII.mono (hsub : Γ ⊆ Δ) (h : DerivesII Γ A) : DerivesII Δ A :=
  .subst h fun _ hC ↦ .hyp (hsub hC)
theorem DerivesII.cut_insert (hA : DerivesII Γ A) (hB : DerivesII (insert A Γ) B) :
    DerivesII Γ B :=
  .subst hB fun _ hC ↦ (Set.mem_insert_iff.mp hC).elim (fun hEq ↦ hEq ▸ hA) .hyp
theorem derivesII_setOf_derivesII_iff : DerivesII {C | DerivesII Γ C} A ↔ DerivesII Γ A :=
  ⟨fun h ↦ .subst h fun _ hC ↦ hC, fun h ↦ .hyp h⟩

/-- Syntactic compactness of $\mathsf{S3VML\text{--}II}$ (`DerivesII`). -/
theorem derivesII_iff_exists_finset : DerivesII Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
    (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ DerivesII (↑Γ₀) A := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp _ C hC => exact ⟨{C}, by simpa using hC, .hyp (by simp)⟩
  | subst _ _ ihΔ ihΓ => exact finset_of_subst DerivesII .subst DerivesII.mono ihΔ ihΓ
  | efq _ _ ih₁ ih₂ => exact finset_of_binary DerivesII DerivesII.mono .efq ih₁ ih₂
  | notNotI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotI d₀⟩
  | notNotE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotE d₀⟩
  | orI1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI1 d₀⟩
  | orI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI2 d₀⟩
  | orI3 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI3 d₀⟩
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    exact finset_of_orE DerivesII .orE DerivesII.mono ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact finset_of_binary DerivesII DerivesII.mono .andI ih₁ ih₂
  | andE1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE1 d₀⟩
  | andE2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE2 d₀⟩
  | @boxI1 _ C _ ih =>
    rcases ih with ⟨Γ₀, h₀, d₀⟩
    refine ⟨insert (C.or C.neg) (Γ₀.image box), ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_image]
      exact Set.insert_subset_insert (Set.image_mono h₀)
    · rw [Finset.coe_insert, Finset.coe_image]; exact .boxI1 d₀
  | boxI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .boxI2 d₀⟩
  | notOrI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrI d₀⟩
  | notOrE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrE d₀⟩
  | notAndI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndI d₀⟩
  | notAndE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndE d₀⟩
  | notBoxI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxI d₀⟩
  | notBoxE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxE d₀⟩
end DerivesIIMeta

/-- Every propositional Weak Kleene derivation lifts along `ofPropositional` into `DerivesII`. -/
theorem DerivesII.of_weakKleene {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : WeakKleeneFormula.Derives Γ A) :
    DerivesII (ofPropositional '' Γ) (ofPropositional A) := by
  induction h with
  | hyp hA => exact .hyp (Set.mem_image_of_mem ofPropositional hA)
  | subst _ _ ihΔ ihΓ => exact .subst ihΔ (by rintro _ ⟨C, hC, rfl⟩; exact ihΓ C hC)
  | efq _ _ ih₁ ih₂ => exact .efq ih₁ ih₂
  | notNotI _ ih => exact .notNotI ih
  | notNotE _ ih => exact .notNotE ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orI3 _ ih => exact .orI3 ih
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    simp only [Set.image_insert_eq, ofPropositional_and, ofPropositional_neg] at ih₁ ih₂ ih₃
    exact .orE ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | notOrI _ ih => exact .notOrI ih
  | notOrE _ ih => exact .notOrE ih
  | notAndI _ ih => exact .notAndI ih
  | notAndE _ ih => exact .notAndE ih

/-- Syntactic inconsistency in $\mathsf{S3VML\text{--}II}$ (`DerivesII`). -/
def IsInconsistentII (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ∀ A, DerivesII Γ A
lemma isInconsistentII_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsInconsistentII Γ = ∀ A, DerivesII Γ A := by rfl
/-- Syntactic consistency in $\mathsf{S3VML\text{--}II}$ (`DerivesII`). -/
def IsConsistentII (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ¬ IsInconsistentII Γ
lemma isConsistentII_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsConsistentII Γ = ¬ IsInconsistentII Γ := by rfl
/-- Maximal consistent set (`IsMCSII`) in $\mathsf{S3VML\text{--}II}$: syntactically consistent,
deductively closed under `DerivesII`, and three-branch disjunctively saturated. -/
def IsMCSII (Δ : Set (ModalWeakKleeneFormula P)) : Prop :=
  IsConsistentII Δ ∧ (∀ A, DerivesII Δ A → A ∈ Δ) ∧
    ∀ A B : ModalWeakKleeneFormula P,
      A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ
lemma isMCSII_def (Δ : Set (ModalWeakKleeneFormula P)) :
    IsMCSII Δ = (IsConsistentII Δ ∧ (∀ A, DerivesII Δ A → A ∈ Δ) ∧
      ∀ A B : ModalWeakKleeneFormula P,
        A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ) := by rfl

section ConsistencyIILemmas
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem isInconsistentII_iff : IsInconsistentII Γ ↔ ∀ C, DerivesII Γ C := Iff.rfl
@[simp, grind =] theorem isConsistentII_iff : IsConsistentII Γ ↔ ¬ IsInconsistentII Γ := Iff.rfl
theorem isConsistentII_iff_exists_not_derivesII : IsConsistentII Γ ↔ ∃ C, ¬ DerivesII Γ C := by
  rw [isConsistentII_iff, isInconsistentII_iff]; push Not; rfl
@[grind =] theorem isMCSII_iff : IsMCSII Δ ↔ IsConsistentII Δ ∧ (∀ C, DerivesII Δ C → C ∈ Δ) ∧
    ∀ C D : ModalWeakKleeneFormula P,
      C.or D ∈ Δ → C.and D ∈ Δ ∨ C.and D.neg ∈ Δ ∨ C.neg.and D ∈ Δ := Iff.rfl
theorem IsMCSII.isConsistentII (hΔ : IsMCSII Δ) : IsConsistentII Δ := hΔ.1
theorem IsMCSII.mem_of_derivesII (hΔ : IsMCSII Δ) (h : DerivesII Δ A) : A ∈ Δ := hΔ.2.1 A h
theorem IsMCSII.or_mem_cases (hΔ : IsMCSII Δ) (h : A.or B ∈ Δ) :
    A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ := hΔ.2.2 A B h
theorem IsMCSII.not_mem_and_neg_mem (hΔ : IsMCSII Δ) (C : ModalWeakKleeneFormula P) :
    ¬ (C ∈ Δ ∧ C.neg ∈ Δ) := fun ⟨hC, hnC⟩ ↦
  isConsistentII_iff.mp hΔ.isConsistentII
    (isInconsistentII_iff.mpr fun _ ↦ .efq (.hyp hC) (.hyp hnC))
theorem IsMCSII.neg_neg_mem_iff (hΔ : IsMCSII Δ) : A.neg.neg ∈ Δ ↔ A ∈ Δ :=
  ⟨fun h ↦ hΔ.mem_of_derivesII (.notNotE (.hyp h)),
    fun h ↦ hΔ.mem_of_derivesII (.notNotI (.hyp h))⟩
theorem IsMCSII.mem_or_iff (hΔ : IsMCSII Δ) :
    A.or B ∈ Δ ↔ (A ∈ Δ ∧ B ∈ Δ) ∨ (A ∈ Δ ∧ B.neg ∈ Δ) ∨ (A.neg ∈ Δ ∧ B ∈ Δ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases hΔ.or_mem_cases h with h₁ | h₂ | h₃
    · exact Or.inl ⟨hΔ.mem_of_derivesII (.andE1 (.hyp h₁)),
        hΔ.mem_of_derivesII (.andE2 (.hyp h₁))⟩
    · exact Or.inr (Or.inl ⟨hΔ.mem_of_derivesII (.andE1 (.hyp h₂)),
        hΔ.mem_of_derivesII (.andE2 (.hyp h₂))⟩)
    · exact Or.inr (Or.inr ⟨hΔ.mem_of_derivesII (.andE1 (.hyp h₃)),
        hΔ.mem_of_derivesII (.andE2 (.hyp h₃))⟩)
  · rcases h with ⟨hA, hB⟩ | ⟨hA, hBn⟩ | ⟨hAn, hB⟩
    · exact hΔ.mem_of_derivesII (.orI3 (.andI (.hyp hA) (.hyp hB)))
    · exact hΔ.mem_of_derivesII (.orI2 (.andI (.hyp hA) (.hyp hBn)))
    · exact hΔ.mem_of_derivesII (.orI1 (.andI (.hyp hAn) (.hyp hB)))
theorem IsMCSII.mem_or_neg_mem_iff (hΔ : IsMCSII Δ) : A.or A.neg ∈ Δ ↔ A ∈ Δ ∨ A.neg ∈ Δ := by
  rw [hΔ.mem_or_iff, hΔ.neg_neg_mem_iff]
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ Or.inl h₁.1) (fun h₂ ↦ h₂.elim (fun h₃ ↦ Or.inl h₃.1)
    (fun h₄ ↦ Or.inr h₄.1)), fun h ↦ h.elim (fun hA ↦ Or.inr (Or.inl ⟨hA, hA⟩))
    (fun hnA ↦ Or.inr (Or.inr ⟨hnA, hnA⟩))⟩
/-- General Zorn–Lindenbaum extension lemma for $\mathsf{S3VML\text{--}II}$ over `P : Type u`. -/
theorem exists_isMCSII_superset (h : ¬ DerivesII Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSII Λ ∧ ¬ DerivesII Λ A := by
  rcases zorn_lindenbaum DerivesII .hyp DerivesII.mono DerivesII.cut_insert .orE
    derivesII_iff_exists_finset.mp h with ⟨Λ, hΓΛ, hnotΛ, hcl, hor⟩
  exact ⟨Λ, hΓΛ, ⟨isConsistentII_iff_exists_not_derivesII.mpr ⟨A, hnotΛ⟩, hcl, hor⟩, hnotΛ⟩
/-- Whenever `¬ DerivesII Γ A`, `Γ` extends to an `IsMCSII` set `Λ ⊇ Γ` omitting `A`. -/
theorem exists_isMCSII_superset_not_mem (h : ¬ DerivesII Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSII Λ ∧ A ∉ Λ :=
  let ⟨Λ, hΓΛ, hΛ, hnotΛ⟩ := exists_isMCSII_superset h
  ⟨Λ, hΓΛ, hΛ, fun hA ↦ hnotΛ (.hyp hA)⟩
end ConsistencyIILemmas

/-! ### Soundness, Canonical Model--II, Truth Lemma, and Strong Completeness -/

/-- Pointed-model soundness of `DerivesII` over any three-valued Kripke Model--II `(S, R, V)`. -/
theorem DerivesII.satisfiesII {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesII Γ A) {S : Type w} {R : S → S → Prop} {V : S → P → Kleene3}
    (hM : IsModelII R V) {s : S} (hΓ : ∀ B ∈ Γ, B.SatisfiesII R V s) : A.SatisfiesII R V s := by
  induction h generalizing s with
  | hyp hA => exact hΓ _ hA
  | subst _ _ ihΔ ihΓ => exact ihΔ fun C hC ↦ ihΓ C hC hΓ
  | efq _ _ ih₁ ih₂ => exact False.elim (not_satisfiesII_and_satisfiesII_neg ⟨ih₁ hΓ, ih₂ hΓ⟩)
  | notNotI _ ih => exact satisfiesII_neg_neg.mpr (ih hΓ)
  | notNotE _ ih => exact satisfiesII_neg_neg.mp (ih hΓ)
  | orI1 _ ih => exact satisfiesII_or_iff_cases.mpr (Or.inr (Or.inr (satisfiesII_and.mp (ih hΓ))))
  | orI2 _ ih => exact satisfiesII_or_iff_cases.mpr (Or.inr (Or.inl (satisfiesII_and.mp (ih hΓ))))
  | orI3 _ ih => exact satisfiesII_or_iff_cases.mpr (Or.inl (satisfiesII_and.mp (ih hΓ)))
  | @orE Γ' _ _ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    have lift {H : ModalWeakKleeneFormula P} (hH : H.SatisfiesII R V s) :
        ∀ D ∈ insert H Γ', D.SatisfiesII R V s :=
      fun D hD ↦ (Set.mem_insert_iff.mp hD).elim (fun hEq ↦ hEq ▸ hH) (hΓ D)
    rcases satisfiesII_or_iff_cases.mp (ih₀ hΓ) with h₁ | h₂ | h₃
    · exact ih₁ (lift (satisfiesII_and.mpr h₁))
    · exact ih₂ (lift (satisfiesII_and.mpr h₂))
    · exact ih₃ (lift (satisfiesII_and.mpr h₃))
  | andI _ _ ih₁ ih₂ => exact satisfiesII_and.mpr ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andE1 _ ih => exact (satisfiesII_and.mp (ih hΓ)).1
  | andE2 _ ih => exact (satisfiesII_and.mp (ih hΓ)).2
  | boxI1 _ ih =>
    exact satisfiesII_box_iff_or_neg_self.mpr ⟨hΓ _ (Set.mem_insert _ _), fun t hst ↦
      ih fun B hB ↦ (satisfiesII_box.mp
        (hΓ B.box (Set.mem_insert_of_mem _ (Set.mem_image_of_mem box hB)))).2 t hst⟩
  | boxI2 _ ih => exact hM.satisfiesII_box_or_neg_self_of_or_neg_self (ih hΓ)
  | notOrI _ ih => exact satisfiesII_neg_or.mpr (satisfiesII_and.mp (ih hΓ))
  | notOrE _ ih => exact satisfiesII_and.mpr (satisfiesII_neg_or.mp (ih hΓ))
  | notAndI _ ih => exact satisfiesII_neg_and.mpr (ih hΓ)
  | notAndE _ ih => exact satisfiesII_neg_and.mp (ih hΓ)
  | notBoxI _ ih => exact satisfiesII_box_or_neg_box_iff.mpr (ih hΓ)
  | notBoxE _ ih => exact satisfiesII_box_or_neg_box_iff.mp (ih hΓ)

/-- Soundness of $\mathsf{S3VML\text{--}II}$: `DerivesII Γ A → EntailsII Γ A`. -/
theorem DerivesII.entailsII {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesII Γ A) : EntailsII Γ A :=
  entailsII_iff.mpr fun _ _ _ _ hM _ hΓ ↦ h.satisfiesII hM hΓ

/-- Canonical world carrier for $\mathsf{S3VML\text{--}II}$: the subtype of all `IsMCSII` sets. -/
abbrev CanonicalWorldII (P : Type u) : Type u := {Δ : Set (ModalWeakKleeneFormula P) // IsMCSII Δ}
/-- Canonical accessibility relation on `CanonicalWorldII P`. -/
def canonicalRelII (Δ Θ : CanonicalWorldII P) : Prop :=
  ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1
lemma canonicalRelII_def (Δ Θ : CanonicalWorldII P) :
    canonicalRelII Δ Θ = ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := by rfl
@[simp, grind =] theorem canonicalRelII_iff {Δ Θ : CanonicalWorldII P} :
    canonicalRelII Δ Θ ↔ ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := Iff.rfl

private noncomputable def canonicalValAuxII (Δ : Set (ModalWeakKleeneFormula P)) (p : P) :
    Kleene3 :=
  @ite _ (var p ∈ Δ ∧ (var p).neg ∉ Δ) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ ∧ (var p).neg ∈ Δ) (Classical.propDecidable _) .falseVal .undef)
private lemma canonicalValAuxII_eq_trueVal_iff {Δ : Set (ModalWeakKleeneFormula P)}
    (hΔ : IsMCSII Δ) {p : P} : canonicalValAuxII Δ p = .trueVal ↔ var p ∈ Δ := by
  dsimp [canonicalValAuxII]; split_ifs with h₁ h₂
  · exact ⟨fun _ ↦ h₁.1, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun hp ↦ absurd hp h₂.1⟩
  · exact ⟨nofun, fun hp ↦ h₁ ⟨hp, fun hnp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩⟩⟩
private lemma canonicalValAuxII_eq_falseVal_iff {Δ : Set (ModalWeakKleeneFormula P)}
    (hΔ : IsMCSII Δ) {p : P} : canonicalValAuxII Δ p = .falseVal ↔ (var p).neg ∈ Δ := by
  dsimp [canonicalValAuxII]; split_ifs with h₁ h₂
  · exact ⟨nofun, fun hnp ↦ False.elim (h₁.2 hnp)⟩
  · exact ⟨fun _ ↦ h₂.2, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun hnp ↦ h₂ ⟨fun hp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩, hnp⟩⟩

/-- Canonical three-valued valuation on `CanonicalWorldII P`, assigning `.trueVal` when
`var p ∈ Δ.1`, `.falseVal` when `(var p).neg ∈ Δ.1`, and `.undef` otherwise. -/
noncomputable def canonicalValII (Δ : CanonicalWorldII P) (p : P) : Kleene3 :=
  @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef)
lemma canonicalValII_def (Δ : CanonicalWorldII P) (p : P) : canonicalValII Δ p =
    @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
      (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef) := by
  rfl
@[simp, grind =] theorem canonicalValII_eq_trueVal_iff {Δ : CanonicalWorldII P} {p : P} :
    canonicalValII Δ p = .trueVal ↔ var p ∈ Δ.1 := canonicalValAuxII_eq_trueVal_iff Δ.2
@[simp, grind =] theorem canonicalValII_eq_falseVal_iff {Δ : CanonicalWorldII P} {p : P} :
    canonicalValII Δ p = .falseVal ↔ (var p).neg ∈ Δ.1 := canonicalValAuxII_eq_falseVal_iff Δ.2
@[simp, grind =] theorem canonicalValII_eq_undef_iff {Δ : CanonicalWorldII P} {p : P} :
    canonicalValII Δ p = .undef ↔ var p ∉ Δ.1 ∧ (var p).neg ∉ Δ.1 := by
  rw [← canonicalValII_eq_trueVal_iff, ← canonicalValII_eq_falseVal_iff]
  cases canonicalValII Δ p <;> simp

/-- Verification that the canonical Kripke model `(CanonicalWorldII P, canonicalRelII,
canonicalValII)` satisfies the Case II epistemic persistence condition `IsModelII`, via
`DerivesII.boxI2`. -/
theorem isModelII_canonicalValII : IsModelII (canonicalRelII (P := P)) canonicalValII := by
  rw [isModelII_iff]
  intro Δ p hΔu Θ hR
  cases hΘ : canonicalValII Θ p with
  | undef => rfl
  | trueVal =>
    have hp : var p ∈ Θ.1 := canonicalValII_eq_trueVal_iff.mp hΘ
    have hbox : ((var p).or (var p).neg).box ∈ Θ.1 :=
      Θ.2.mem_of_derivesII (.boxI2 (.hyp (Θ.2.mem_or_neg_mem_iff.mpr (Or.inl hp))))
    rcases Δ.2.mem_or_neg_mem_iff.mp (hR _ hbox) with hpΔ | hnpΔ
    · exact absurd hpΔ (canonicalValII_eq_undef_iff.mp hΔu).1
    · exact absurd hnpΔ (canonicalValII_eq_undef_iff.mp hΔu).2
  | falseVal =>
    have hnp : (var p).neg ∈ Θ.1 := canonicalValII_eq_falseVal_iff.mp hΘ
    have hbox : ((var p).or (var p).neg).box ∈ Θ.1 :=
      Θ.2.mem_of_derivesII (.boxI2 (.hyp (Θ.2.mem_or_neg_mem_iff.mpr (Or.inr hnp))))
    rcases Δ.2.mem_or_neg_mem_iff.mp (hR _ hbox) with hpΔ | hnpΔ
    · exact absurd hpΔ (canonicalValII_eq_undef_iff.mp hΔu).1
    · exact absurd hnpΔ (canonicalValII_eq_undef_iff.mp hΔu).2

private lemma exists_canonicalRelII_not_mem_of_box_not_mem {Δ : CanonicalWorldII P}
    {D : ModalWeakKleeneFormula P} (hdef : D.or D.neg ∈ Δ.1) (h : D.box ∉ Δ.1) :
    ∃ Θ : CanonicalWorldII P, canonicalRelII Δ Θ ∧ D ∉ Θ.1 := by
  have hnot : ¬ DerivesII {C | C.box ∈ Δ.1} D := by
    intro hd
    refine h (Δ.2.mem_of_derivesII ((DerivesII.boxI1 hd).mono ?_))
    rintro x (rfl | ⟨C, hC, rfl⟩)
    · exact hdef
    · exact hC
  rcases exists_isMCSII_superset_not_mem hnot with ⟨Θ₀, hsub, hΘ₀, hDnot⟩
  exact ⟨⟨Θ₀, hΘ₀⟩, fun B hB ↦ hsub hB, hDnot⟩

/-- Simultaneous canonical Truth Lemma for $\mathsf{S3VML\text{--}II}$. -/
theorem evalII_canonicalValII_eq_trueVal_iff_and_neg (B : ModalWeakKleeneFormula P)
    (Δ : CanonicalWorldII P) :
    (B.evalII canonicalRelII canonicalValII Δ = .trueVal ↔ B ∈ Δ.1) ∧
      (B.neg.evalII canonicalRelII canonicalValII Δ = .trueVal ↔ B.neg ∈ Δ.1) := by
  induction B generalizing Δ with
  | var p =>
    exact ⟨by rw [evalII_var, canonicalValII_eq_trueVal_iff],
      by rw [evalII_neg, evalII_var, Kleene3.wkNeg_eq_trueVal_iff, canonicalValII_eq_falseVal_iff]⟩
  | neg C ih =>
    exact ⟨(ih Δ).2, by
      rw [evalII_neg, evalII_neg, Kleene3.wkNeg_wkNeg, (ih Δ).1, Δ.2.neg_neg_mem_iff]⟩
  | and C D ihC ihD =>
    refine ⟨?_, ?_⟩
    · rw [evalII_and, Kleene3.wkAnd_eq_trueVal_iff, (ihC Δ).1, (ihD Δ).1]
      exact ⟨fun ⟨hC, hD⟩ ↦ Δ.2.mem_of_derivesII (.andI (.hyp hC) (.hyp hD)),
        fun hCD ↦ ⟨Δ.2.mem_of_derivesII (.andE1 (.hyp hCD)),
          Δ.2.mem_of_derivesII (.andE2 (.hyp hCD))⟩⟩
    · rw [← satisfiesII_iff, satisfiesII_neg_and, satisfiesII_or_iff_cases]
      simp only [satisfiesII_neg_neg]
      simp only [satisfiesII_iff, (ihC Δ).1, (ihC Δ).2, (ihD Δ).1, (ihD Δ).2]
      have hdm : (C.and D).neg ∈ Δ.1 ↔ C.neg.or D.neg ∈ Δ.1 :=
        ⟨fun h ↦ Δ.2.mem_of_derivesII (.notAndE (.hyp h)),
          fun h ↦ Δ.2.mem_of_derivesII (.notAndI (.hyp h))⟩
      rw [hdm, Δ.2.mem_or_iff, Δ.2.neg_neg_mem_iff, Δ.2.neg_neg_mem_iff]
  | or C D ihC ihD =>
    refine ⟨by rw [← satisfiesII_iff, satisfiesII_or_iff_cases]; simp only [satisfiesII_iff,
      (ihC Δ).1, (ihC Δ).2, (ihD Δ).1, (ihD Δ).2, Δ.2.mem_or_iff], ?_⟩
    rw [← satisfiesII_iff, satisfiesII_neg_or, satisfiesII_iff, satisfiesII_iff,
      (ihC Δ).2, (ihD Δ).2]
    exact ⟨fun ⟨hCn, hDn⟩ ↦ Δ.2.mem_of_derivesII (.notOrI (.andI (.hyp hCn) (.hyp hDn))),
      fun h ↦ ⟨Δ.2.mem_of_derivesII (.andE1 (.notOrE (.hyp h))),
        Δ.2.mem_of_derivesII (.andE2 (.notOrE (.hyp h)))⟩⟩
  | box C ih =>
    have hdef_iff : (C.or C.neg).SatisfiesII canonicalRelII canonicalValII Δ ↔
        C.or C.neg ∈ Δ.1 := by
      rw [satisfiesII_or_neg_self_iff, ← satisfiesII_or_satisfiesII_neg_iff, satisfiesII_iff,
        satisfiesII_iff, (ih Δ).1, (ih Δ).2, Δ.2.mem_or_neg_mem_iff]
    refine ⟨?_, ?_⟩
    · rw [← satisfiesII_iff, satisfiesII_box_iff_or_neg_self, hdef_iff]
      simp only [satisfiesII_iff, fun Θ ↦ (ih Θ).1]
      refine ⟨fun ⟨hdef, hall⟩ ↦ ?_, fun hbox ↦ ?_⟩
      · by_contra hnot
        rcases exists_canonicalRelII_not_mem_of_box_not_mem hdef hnot with ⟨Θ, hR, hCnot⟩
        exact hCnot (hall Θ hR)
      · exact ⟨Δ.2.mem_of_derivesII (.notBoxE (.hyp (Δ.2.mem_or_neg_mem_iff.mpr (Or.inl hbox)))),
          fun Θ hR ↦ hR C hbox⟩
    · rw [← satisfiesII_iff, satisfiesII_neg_box_iff_or]
      simp only [satisfiesII_iff, fun Θ ↦ (ih Θ).1, (ih Δ).2]
      refine ⟨fun ⟨hC_or, Θ, hR, hCnot⟩ ↦ ?_, fun hneg ↦ ?_⟩
      · have hdef : C.or C.neg ∈ Δ.1 := Δ.2.mem_or_neg_mem_iff.mpr hC_or
        rcases Δ.2.mem_or_neg_mem_iff.mp (Δ.2.mem_of_derivesII (.notBoxI (.hyp hdef))) with
          hbox | hneg
        · exact False.elim (hCnot (hR C hbox))
        · exact hneg
      · have hdef : C.or C.neg ∈ Δ.1 :=
          Δ.2.mem_of_derivesII (.notBoxE (.hyp (Δ.2.mem_or_neg_mem_iff.mpr (Or.inr hneg))))
        have hbox_not : C.box ∉ Δ.1 := fun hbox ↦ Δ.2.not_mem_and_neg_mem C.box ⟨hbox, hneg⟩
        rcases exists_canonicalRelII_not_mem_of_box_not_mem hdef hbox_not with ⟨Θ, hR, hCnot⟩
        exact ⟨Δ.2.mem_or_neg_mem_iff.mp hdef, Θ, hR, hCnot⟩

section CompletenessII
variable {Γ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
  {Δ : CanonicalWorldII P}
theorem evalII_canonicalValII_eq_trueVal_iff :
    B.evalII canonicalRelII canonicalValII Δ = .trueVal ↔ B ∈ Δ.1 :=
  (evalII_canonicalValII_eq_trueVal_iff_and_neg B Δ).1
/-- Canonical Truth Lemma (`SatisfiesII` form) for $\mathsf{S3VML\text{--}II}$. -/
theorem satisfiesII_canonicalValII_iff : B.SatisfiesII canonicalRelII canonicalValII Δ ↔ B ∈ Δ.1 :=
  satisfiesII_iff.trans evalII_canonicalValII_eq_trueVal_iff
theorem evalII_canonicalValII_eq_falseVal_iff :
    B.evalII canonicalRelII canonicalValII Δ = .falseVal ↔ B.neg ∈ Δ.1 := by
  rw [← Kleene3.wkNeg_eq_trueVal_iff, ← evalII_neg]
  exact (evalII_canonicalValII_eq_trueVal_iff_and_neg B Δ).2
theorem evalII_canonicalValII_eq_undef_iff :
    B.evalII canonicalRelII canonicalValII Δ = .undef ↔ B ∉ Δ.1 ∧ B.neg ∉ Δ.1 := by
  rw [← evalII_canonicalValII_eq_trueVal_iff, ← evalII_canonicalValII_eq_falseVal_iff]
  cases B.evalII canonicalRelII canonicalValII Δ <;> simp
/-- Strong completeness of $\mathsf{S3VML\text{--}II}$: `EntailsII Γ A → DerivesII Γ A`. -/
theorem derivesII_of_entailsII (h : EntailsII Γ A) : DerivesII Γ A := by
  by_contra hnot
  rcases exists_isMCSII_superset_not_mem hnot with ⟨Λ, hΓΛ, hΛ, hAnot⟩
  exact hAnot <| satisfiesII_canonicalValII_iff.mp <|
    h.satisfiesII isModelII_canonicalValII (s := (⟨Λ, hΛ⟩ : CanonicalWorldII P)) fun _ hC ↦
      satisfiesII_canonicalValII_iff.mpr (hΓΛ hC)
/-- Soundness and strong completeness of $\mathsf{S3VML\text{--}II}$
(`DerivesII ↔ EntailsII`). -/
theorem derivesII_iff_entailsII : DerivesII Γ A ↔ EntailsII Γ A :=
  ⟨DerivesII.entailsII, derivesII_of_entailsII⟩
/-- Semantic entailment compactness under Semantics II. -/
theorem entailsII_iff_exists_finset : EntailsII Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
    (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ EntailsII (↑Γ₀) A := by
  simp_rw [← derivesII_iff_entailsII]; exact derivesII_iff_exists_finset
end CompletenessII

/-- No modal formula is derivable from `∅` in $\mathsf{S3VML\text{--}II}$. -/
theorem not_derivesII_empty (A : ModalWeakKleeneFormula P) : ¬ DerivesII ∅ A :=
  fun h ↦ not_entailsII_empty A h.entailsII
/-- Over a nonempty variable carrier `P`, `∅` is syntactically consistent in `DerivesII`. -/
theorem isConsistentII_empty [Nonempty P] :
    IsConsistentII (∅ : Set (ModalWeakKleeneFormula P)) :=
  let ⟨p₀⟩ := ‹Nonempty P›
  isConsistentII_iff_exists_not_derivesII.mpr ⟨var p₀, not_derivesII_empty (var p₀)⟩
/-- Over a nonempty variable carrier `P`, `∅` is a maximal consistent set in `DerivesII`. -/
theorem isMCSII_empty [Nonempty P] : IsMCSII (∅ : Set (ModalWeakKleeneFormula P)) :=
  ⟨isConsistentII_empty, fun A hA ↦ False.elim (not_derivesII_empty A hA), by simp⟩

/-! ### Modal Derivations, Separations, and Model--II Growth Witnesses -/

/-- Epistemic definedness persistence `{p ∨ ¬p} ⊢_II □(p ∨ ¬p)` via `DerivesII.boxI2`, separating
Case II from Case I. -/
theorem derivesII_box_or_neg_of_or_neg (p : P) :
    DerivesII {(var p).or (var p).neg} (((var p).or (var p).neg).box) :=
  .boxI2 (.hyp rfl)

/-- Unlike Case I, a boxed contradiction `□(p ∧ ¬p)` does not derive `□q` for `p ≠ q` in
$\mathsf{S3VML\text{--}II}$, because `□q` requires local definedness of `q` at the current world. -/
theorem not_derivesII_box_of_box_contradiction {p q : P} (hpq : p ≠ q) :
    ¬ DerivesII {((var p).and (var p).neg).box} (var q).box := by
  classical
  intro hd
  let R : Unit → Unit → Prop := fun _ _ ↦ False
  let V : Unit → P → Kleene3 := fun _ r ↦ if r = p then .trueVal else .undef
  have hM : IsModelII R V := fun _ _ _ _ hR ↦ False.elim hR
  have hprem : (((var p).and (var p).neg).box).SatisfiesII R V () := by
    rw [satisfiesII_box]
    refine ⟨?_, fun _ hR ↦ False.elim hR⟩
    simp [V]
  have hq : ((var q).box).SatisfiesII R V () := hd.satisfiesII hM fun B hB ↦ hB.symm ▸ hprem
  have hqdef : (var q).evalII R V () ≠ .undef := (satisfiesII_box.mp hq).1
  simp [V, hpq.symm] at hqdef

/-- Reflexivity elimination `□p ⊢_II p` is unprovable in `DerivesII`. -/
theorem not_derivesII_self_of_box (p : P) : ¬ DerivesII {(var p).box} (var p) := by
  intro hd
  let R : Unit → Unit → Prop := fun _ _ ↦ False
  let V : Unit → P → Kleene3 := fun _ _ ↦ .falseVal
  have hM : IsModelII R V := fun _ _ _ _ hR ↦ False.elim hR
  have hbox : ((var p).box).SatisfiesII R V () :=
    satisfiesII_box.mpr ⟨by simp [V], fun _ hR ↦ False.elim hR⟩
  have hp : (var p).SatisfiesII R V () := hd.satisfiesII hM fun B hB ↦ hB.symm ▸ hbox
  rw [satisfiesII_var] at hp; exact absurd hp nofun

/-- Non-degenerate two-world Model--II growth witness: `p` transitions from `.undef` at `w₀` to
`.trueVal` at `w₁` while `q` remains `.trueVal` at both worlds; `IsModelII R V` holds, `□q` is
satisfied at both worlds, and `p ∨ ¬p` fails at `w₀` (evaluates to `.undef`) while holding at
`w₁`. -/
theorem exists_nontrivial_isModelII_growth {p q : P} (hpq : p ≠ q) :
    ∃ (S : Type) (R : S → S → Prop) (V : S → P → Kleene3) (w₀ w₁ : S),
      w₀ ≠ w₁ ∧ R w₀ w₁ ∧ IsModelII R V ∧
        V w₀ p = .undef ∧ V w₁ p = .trueVal ∧ V w₀ q = .trueVal ∧ V w₁ q = .trueVal ∧
        (var q).box.SatisfiesII R V w₀ ∧ (var q).box.SatisfiesII R V w₁ ∧
        ¬ ((var p).or (var p).neg).SatisfiesII R V w₀ ∧
        ((var p).or (var p).neg).SatisfiesII R V w₁ := by
  classical
  let R : Bool → Bool → Prop := fun a b ↦ a ≤ b
  let V : Bool → P → Kleene3 := fun b r ↦
    if r = p then (bif b then .trueVal else .undef)
    else if r = q then .trueVal else .undef
  have hM : IsModelII R V := by
    rw [isModelII_iff]
    intro s r hsu t hts
    cases s <;> cases t
    · exact hsu
    · exact absurd hts (by decide)
    · by_cases hrp : r = p
      · subst hrp; simp [V] at hsu
      · by_cases hrq : r = q
        · subst hrq; simp [V, hpq.symm] at hsu
        · simp [V, hrp, hrq]
    · exact hsu
  have hq0 : V false q = .trueVal := by simp [V, hpq.symm]
  have hq1 : V true q = .trueVal := by simp [V, hpq.symm]
  have hboxq : ∀ s : Bool, (var q).box.SatisfiesII R V s := fun s ↦ by
    rw [satisfiesII_box]
    refine ⟨?_, fun t _ ↦ by cases t <;> simp [hq0, hq1]⟩
    cases s <;> simp [hq0, hq1]
  refine ⟨Bool, R, V, false, true, by decide, by decide, hM, by simp [V], by simp [V],
    hq0, hq1, hboxq false, hboxq true, ?_, ?_⟩
  · rw [satisfiesII_or_neg_self_iff, evalII_var]; simp [V]
  · rw [satisfiesII_or_neg_self_iff, evalII_var]; simp [V]

end ModalWeakKleeneFormula

end Papers.arxiv_2209_13079
