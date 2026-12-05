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
public import Papers.arxiv_2209_13079.CaseII

import Mathlib.Order.Zorn

/-!
# Case II (Epistemic) $\mathsf{S4}$ Three-Valued Modal Logic: Natural Deduction and Completeness

Natural deduction proof system, embedding from `DerivesII`, syntactic compactness,
Zorn–Lindenbaum extension, soundness, canonical $\mathsf{S4}$ Kripke Model--II reflexivity and
transitivity, simultaneous Truth Lemma, strong completeness, and separation witnesses for the
Case II epistemic-temporal $\mathsf{S4}$ modal Weak Kleene logic over `P : Type u` under standard
Lean axioms:
- Natural deduction `DerivesIIS4` replacing `DerivesII.boxI1` with boxed-context necessitation
  `boxI1S4` and adding reflexivity elimination `boxE`, embedding `DerivesII.derivesIIS4`,
  propositional lifting `DerivesIIS4.of_weakKleene`, positive introspection
  `DerivesIIS4.box_box`, syntactic compactness (`derivesIIS4_iff_exists_finset`), consistency and
  maximal consistent sets (`IsInconsistentIIS4`, `IsConsistentIIS4`, `IsMCSIIS4`), and
  Zorn–Lindenbaum extension (`exists_isMCSIIS4_superset`, `exists_isMCSIIS4_superset_not_mem`).
- Soundness (`DerivesIIS4.satisfiesII`, `DerivesIIS4.entailsIIS4`) over reflexive and transitive
  Kripke models--II, canonical $\mathsf{S4}$ Model--II (`CanonicalWorldIIS4`, `canonicalRelIIS4`,
  `refl_canonicalRelIIS4`, `trans_canonicalRelIIS4`, `canonicalValIIS4`,
  `isModelII_canonicalValIIS4`), Truth Lemma (`evalII_canonicalValIIS4_eq_trueVal_iff_and_neg`,
  `satisfiesII_canonicalValIIS4_iff`), strong completeness (`derivesIIS4_of_entailsIIS4`,
  `derivesIIS4_iff_entailsIIS4`), and emptiness (`not_derivesIIS4_empty`,
  `isConsistentIIS4_empty`, `isMCSIIS4_empty`).
- Separation and non-degenerate $\mathsf{S4}$ Model--II witnesses
  (`derivesIIS4_box_of_box_contradiction`, `derivesIIS4_self_of_box`,
  `not_derivesIIS4_box_of_self`, `exists_nontrivial_isModelII_s4`).

## Main declarations

- `ModalWeakKleeneFormula.DerivesIIS4`, `ModalWeakKleeneFormula.DerivesII.derivesIIS4`,
  `ModalWeakKleeneFormula.derivesIIS4_iff_exists_finset`,
  `ModalWeakKleeneFormula.DerivesIIS4.of_weakKleene`,
  `ModalWeakKleeneFormula.DerivesIIS4.box_box`, `ModalWeakKleeneFormula.IsConsistentIIS4`,
  `ModalWeakKleeneFormula.IsMCSIIS4`, `ModalWeakKleeneFormula.exists_isMCSIIS4_superset`.
- `ModalWeakKleeneFormula.DerivesIIS4.satisfiesII`,
  `ModalWeakKleeneFormula.DerivesIIS4.entailsIIS4`, `ModalWeakKleeneFormula.CanonicalWorldIIS4`,
  `ModalWeakKleeneFormula.canonicalRelIIS4`, `ModalWeakKleeneFormula.refl_canonicalRelIIS4`,
  `ModalWeakKleeneFormula.trans_canonicalRelIIS4`, `ModalWeakKleeneFormula.canonicalValIIS4`,
  `ModalWeakKleeneFormula.isModelII_canonicalValIIS4`.
- `ModalWeakKleeneFormula.evalII_canonicalValIIS4_eq_trueVal_iff_and_neg`,
  `ModalWeakKleeneFormula.satisfiesII_canonicalValIIS4_iff`,
  `ModalWeakKleeneFormula.derivesIIS4_of_entailsIIS4`,
  `ModalWeakKleeneFormula.derivesIIS4_iff_entailsIIS4`,
  `ModalWeakKleeneFormula.not_derivesIIS4_empty`, `ModalWeakKleeneFormula.isMCSIIS4_empty`.
- `ModalWeakKleeneFormula.derivesIIS4_box_of_box_contradiction`,
  `ModalWeakKleeneFormula.exists_nontrivial_isModelII_s4`.

## Source correspondence

Corresponds to the Case II $\mathsf{S4}$ remark in `main.tex`
(within `\label{sec.caseII}`, using `\label{def.semII}`):
- Proof system: `DerivesIIS4`, `DerivesII.derivesIIS4`, `derivesIIS4_iff_exists_finset`,
  `DerivesIIS4.of_weakKleene`, `DerivesIIS4.box_box`, `IsInconsistentIIS4`, `IsConsistentIIS4`,
  `IsMCSIIS4`, `exists_isMCSIIS4_superset`, `exists_isMCSIIS4_superset_not_mem`,
  `derivesIIS4_box_of_box_contradiction`, `exists_nontrivial_isModelII_s4`.
- Soundness and strong completeness over $\mathsf{S4}$ Kripke models--II:
  `DerivesIIS4.satisfiesII`, `DerivesIIS4.entailsIIS4`, `CanonicalWorldIIS4`, `canonicalRelIIS4`,
  `refl_canonicalRelIIS4`, `trans_canonicalRelIIS4`, `canonicalValIIS4`,
  `isModelII_canonicalValIIS4`, `evalII_canonicalValIIS4_eq_trueVal_iff_and_neg`,
  `satisfiesII_canonicalValIIS4_iff`, `derivesIIS4_of_entailsIIS4`,
  `derivesIIS4_iff_entailsIIS4`, `entailsIIS4_iff_exists_finset`, `not_derivesIIS4_empty`,
  `isConsistentIIS4_empty`, `isMCSIIS4_empty`.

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

/-! ### Natural Deduction System $\mathsf{S4}$ for Case II, Compactness, and Lindenbaum -/

/-- Natural deduction proof system for Case II three-valued $\mathsf{S4}$ modal Weak Kleene
logic, replacing `DerivesII.boxI1` with boxed-context necessitation `boxI1S4` and adding
`boxE`. -/
inductive DerivesIIS4 : Set (ModalWeakKleeneFormula P) → ModalWeakKleeneFormula P → Prop where
  /-- Assumption rule: any formula `A ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ A} (h : A ∈ Γ) : DerivesIIS4 Γ A
  /-- Simultaneous assumption-grafting (structural cut). -/
  | subst {Γ Δ B} (hΔ : DerivesIIS4 Δ B) (hΓ : ∀ C ∈ Δ, DerivesIIS4 Γ C) : DerivesIIS4 Γ B
  /-- Explosion (`EFQ`): from `A` and `¬A`, derive any formula `B`. -/
  | efq {Γ A B} (h : DerivesIIS4 Γ A) (hn : DerivesIIS4 Γ A.neg) : DerivesIIS4 Γ B
  /-- Double-negation introduction (`¬¬I`): from `A`, derive `¬¬A`. -/
  | notNotI {Γ A} (h : DerivesIIS4 Γ A) : DerivesIIS4 Γ A.neg.neg
  /-- Double-negation elimination (`¬¬E`): from `¬¬A`, derive `A`. -/
  | notNotE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ A.neg.neg) : DerivesIIS4 Γ A
  /-- First guarded disjunction introduction (`∨I₁`): from `¬A ∧ B`, derive `A ∨ B`. -/
  | orI1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.neg.and B)) :
      DerivesIIS4 Γ (A.or B)
  /-- Second guarded disjunction introduction (`∨I₂`): from `A ∧ ¬B`, derive `A ∨ B`. -/
  | orI2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.and B.neg)) :
      DerivesIIS4 Γ (A.or B)
  /-- Third guarded disjunction introduction (`∨I₃`): from `A ∧ B`, derive `A ∨ B`. -/
  | orI3 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.and B)) :
      DerivesIIS4 Γ (A.or B)
  /-- Three-branch disjunction elimination (`∨E`) discharging `A ∧ B`, `A ∧ ¬B`, and `¬A ∧ B`. -/
  | orE {Γ} {A B C : ModalWeakKleeneFormula P} (hor : DerivesIIS4 Γ (A.or B))
      (h₁ : DerivesIIS4 (insert (A.and B) Γ) C) (h₂ : DerivesIIS4 (insert (A.and B.neg) Γ) C)
      (h₃ : DerivesIIS4 (insert (A.neg.and B) Γ) C) : DerivesIIS4 Γ C
  /-- Conjunction introduction (`∧I`): from `A` and `B`, derive `A ∧ B`. -/
  | andI {Γ A B} (hA : DerivesIIS4 Γ A) (hB : DerivesIIS4 Γ B) : DerivesIIS4 Γ (A.and B)
  /-- Left conjunction elimination (`∧E₁`): from `A ∧ B`, derive `A`. -/
  | andE1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.and B)) : DerivesIIS4 Γ A
  /-- Right conjunction elimination (`∧E₂`): from `A ∧ B`, derive `B`. -/
  | andE2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.and B)) : DerivesIIS4 Γ B
  /-- $\mathsf{S4}$ modal necessitation (`□I₁'`): from `(box '' Γ) ⊢ A`, derive
  `(box '' Γ) ⊢ □A`. -/
  | boxI1S4 {Γ A} (h : DerivesIIS4 (box '' Γ) A) : DerivesIIS4 (box '' Γ) A.box
  /-- Epistemic definedness persistence (`□I₂`): from `Γ ⊢ A ∨ ¬A`, derive `Γ ⊢ □(A ∨ ¬A)`. -/
  | boxI2 {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.or A.neg)) :
      DerivesIIS4 Γ ((A.or A.neg).box)
  /-- Modal reflexivity elimination (`□E`): from `□A`, derive `A`. -/
  | boxE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ A.box) : DerivesIIS4 Γ A
  /-- Negated disjunction introduction (`¬∨I`): from `¬A ∧ ¬B`, derive `¬(A ∨ B)`. -/
  | notOrI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.neg.and B.neg)) :
      DerivesIIS4 Γ (A.or B).neg
  /-- Negated disjunction elimination (`¬∨E`): from `¬(A ∨ B)`, derive `¬A ∧ ¬B`. -/
  | notOrE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.or B).neg) :
      DerivesIIS4 Γ (A.neg.and B.neg)
  /-- Negated conjunction introduction (`¬∧I`): from `¬A ∨ ¬B`, derive `¬(A ∧ B)`. -/
  | notAndI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.neg.or B.neg)) :
      DerivesIIS4 Γ (A.and B).neg
  /-- Negated conjunction elimination (`¬∧E`): from `¬(A ∧ B)`, derive `¬A ∨ ¬B`. -/
  | notAndE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.and B).neg) :
      DerivesIIS4 Γ (A.neg.or B.neg)
  /-- Epistemic modal definedness introduction (`¬□I`): from `A ∨ ¬A`, derive `□A ∨ ¬□A`. -/
  | notBoxI {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.or A.neg)) :
      DerivesIIS4 Γ (A.box.or A.box.neg)
  /-- Epistemic modal definedness elimination (`¬□E`): from `□A ∨ ¬□A`, derive `A ∨ ¬A`. -/
  | notBoxE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ (A.box.or A.box.neg)) :
      DerivesIIS4 Γ (A.or A.neg)

section DerivesIIS4Meta
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
theorem DerivesIIS4.mono (hsub : Γ ⊆ Δ) (h : DerivesIIS4 Γ A) : DerivesIIS4 Δ A :=
  .subst h fun _ hC ↦ .hyp (hsub hC)
theorem DerivesIIS4.cut_insert (hA : DerivesIIS4 Γ A) (hB : DerivesIIS4 (insert A Γ) B) :
    DerivesIIS4 Γ B :=
  .subst hB fun _ hC ↦ (Set.mem_insert_iff.mp hC).elim (fun hEq ↦ hEq ▸ hA) .hyp
theorem derivesIIS4_setOf_derivesIIS4_iff :
    DerivesIIS4 {C | DerivesIIS4 Γ C} A ↔ DerivesIIS4 Γ A :=
  ⟨fun h ↦ .subst h fun _ hC ↦ hC, fun h ↦ .hyp h⟩

/-- Every $\mathsf{S3VML\text{--}II}$ derivation embeds into `DerivesIIS4`. -/
theorem DerivesII.derivesIIS4 (h : DerivesII Γ A) : DerivesIIS4 Γ A := by
  induction h with
  | hyp hA => exact .hyp hA
  | subst _ _ ihΔ ihΓ => exact .subst ihΔ ihΓ
  | efq _ _ ih₁ ih₂ => exact .efq ih₁ ih₂
  | notNotI _ ih => exact .notNotI ih
  | notNotE _ ih => exact .notNotE ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orI3 _ ih => exact .orI3 ih
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ => exact .orE ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | boxI1 _ ih =>
    exact (DerivesIIS4.boxI1S4 (.subst ih fun C hC ↦
      .boxE (.hyp (Set.mem_image_of_mem box hC)))).mono (Set.subset_insert _ _)
  | boxI2 _ ih => exact .boxI2 ih
  | notOrI _ ih => exact .notOrI ih
  | notOrE _ ih => exact .notOrE ih
  | notAndI _ ih => exact .notAndI ih
  | notAndE _ ih => exact .notAndE ih
  | notBoxI _ ih => exact .notBoxI ih
  | notBoxE _ ih => exact .notBoxE ih

/-- Syntactic compactness of `DerivesIIS4`. -/
theorem derivesIIS4_iff_exists_finset :
    DerivesIIS4 Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
      (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ DerivesIIS4 (↑Γ₀) A := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp _ C hC => exact ⟨{C}, by simpa using hC, .hyp (by simp)⟩
  | subst _ _ ihΔ ihΓ => exact finset_of_subst DerivesIIS4 .subst DerivesIIS4.mono ihΔ ihΓ
  | efq _ _ ih₁ ih₂ => exact finset_of_binary DerivesIIS4 DerivesIIS4.mono .efq ih₁ ih₂
  | notNotI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotI d₀⟩
  | notNotE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotE d₀⟩
  | orI1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI1 d₀⟩
  | orI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI2 d₀⟩
  | orI3 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI3 d₀⟩
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    exact finset_of_orE DerivesIIS4 .orE DerivesIIS4.mono ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact finset_of_binary DerivesIIS4 DerivesIIS4.mono .andI ih₁ ih₂
  | andE1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE1 d₀⟩
  | andE2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE2 d₀⟩
  | @boxI1S4 Γ' _ _ ih =>
    rcases ih with ⟨T₀, hT₀, dT₀⟩
    let g (x : {C // C ∈ T₀}) : ModalWeakKleeneFormula P := Classical.choose (hT₀ x.2)
    have hg (x : {C // C ∈ T₀}) : g x ∈ Γ' ∧ (g x).box = x.1 := Classical.choose_spec (hT₀ x.2)
    have hΓ₀ : (↑(T₀.attach.image g) : Set (ModalWeakKleeneFormula P)) ⊆ Γ' := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, _, rfl⟩; exact (hg x).1
    have hT₀_sub : (↑T₀ : Set (ModalWeakKleeneFormula P)) ⊆ box '' ↑(T₀.attach.image g) := by
      intro C hC; have hC₀ : C ∈ T₀ := Finset.mem_coe.mp hC
      exact ⟨g ⟨C, hC₀⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_attach _ _)), (hg ⟨C, hC₀⟩).2⟩
    exact ⟨(T₀.attach.image g).image box, by rw [Finset.coe_image]; exact Set.image_mono hΓ₀,
      by rw [Finset.coe_image]; exact .boxI1S4 (dT₀.mono hT₀_sub)⟩
  | boxI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .boxI2 d₀⟩
  | boxE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .boxE d₀⟩
  | notOrI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrI d₀⟩
  | notOrE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrE d₀⟩
  | notAndI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndI d₀⟩
  | notAndE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndE d₀⟩
  | notBoxI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxI d₀⟩
  | notBoxE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxE d₀⟩
end DerivesIIS4Meta

/-- Every propositional Weak Kleene derivation lifts along `ofPropositional` into
`DerivesIIS4`. -/
theorem DerivesIIS4.of_weakKleene {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : WeakKleeneFormula.Derives Γ A) :
    DerivesIIS4 (ofPropositional '' Γ) (ofPropositional A) :=
  (DerivesII.of_weakKleene h).derivesIIS4

/-- Positive introspection (`□A ⊢ □□A`) in `DerivesIIS4`, derived via `boxI1S4` on `{A}`. -/
theorem DerivesIIS4.box_box (A : ModalWeakKleeneFormula P) : DerivesIIS4 {A.box} A.box.box := by
  simpa using DerivesIIS4.boxI1S4 (Γ := {A}) (.hyp (Set.mem_image_of_mem box rfl))

/-- Syntactic inconsistency in Case II $\mathsf{S4}$ (`DerivesIIS4`). -/
def IsInconsistentIIS4 (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ∀ A, DerivesIIS4 Γ A
lemma isInconsistentIIS4_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsInconsistentIIS4 Γ = ∀ A, DerivesIIS4 Γ A := by rfl
/-- Syntactic consistency in Case II $\mathsf{S4}$ (`DerivesIIS4`). -/
def IsConsistentIIS4 (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ¬ IsInconsistentIIS4 Γ
lemma isConsistentIIS4_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsConsistentIIS4 Γ = ¬ IsInconsistentIIS4 Γ := by rfl
/-- Maximal consistent set (`IsMCSIIS4`) for Case II $\mathsf{S4}$ (`DerivesIIS4`). -/
def IsMCSIIS4 (Δ : Set (ModalWeakKleeneFormula P)) : Prop :=
  IsConsistentIIS4 Δ ∧ (∀ A, DerivesIIS4 Δ A → A ∈ Δ) ∧
    ∀ A B : ModalWeakKleeneFormula P,
      A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ
lemma isMCSIIS4_def (Δ : Set (ModalWeakKleeneFormula P)) :
    IsMCSIIS4 Δ = (IsConsistentIIS4 Δ ∧ (∀ A, DerivesIIS4 Δ A → A ∈ Δ) ∧
      ∀ A B : ModalWeakKleeneFormula P,
        A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ) := by rfl

section ConsistencyIIS4Lemmas
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem isInconsistentIIS4_iff :
    IsInconsistentIIS4 Γ ↔ ∀ C, DerivesIIS4 Γ C := Iff.rfl
@[simp, grind =] theorem isConsistentIIS4_iff :
    IsConsistentIIS4 Γ ↔ ¬ IsInconsistentIIS4 Γ := Iff.rfl
theorem isConsistentIIS4_iff_exists_not_derivesIIS4 :
    IsConsistentIIS4 Γ ↔ ∃ C, ¬ DerivesIIS4 Γ C := by
  rw [isConsistentIIS4_iff, isInconsistentIIS4_iff]; push Not; rfl
@[grind =] theorem isMCSIIS4_iff :
    IsMCSIIS4 Δ ↔ IsConsistentIIS4 Δ ∧ (∀ C, DerivesIIS4 Δ C → C ∈ Δ) ∧
      ∀ C D : ModalWeakKleeneFormula P,
        C.or D ∈ Δ → C.and D ∈ Δ ∨ C.and D.neg ∈ Δ ∨ C.neg.and D ∈ Δ := Iff.rfl
theorem IsMCSIIS4.isConsistentIIS4 (hΔ : IsMCSIIS4 Δ) : IsConsistentIIS4 Δ := hΔ.1
theorem IsMCSIIS4.mem_of_derivesIIS4 (hΔ : IsMCSIIS4 Δ) (h : DerivesIIS4 Δ A) : A ∈ Δ :=
  hΔ.2.1 A h
theorem IsMCSIIS4.or_mem_cases (hΔ : IsMCSIIS4 Δ) (h : A.or B ∈ Δ) :
    A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ := hΔ.2.2 A B h
/-- Every `IsMCSIIS4` set for `DerivesIIS4` is also an `IsMCSII` set for `DerivesII`. -/
theorem IsMCSIIS4.isMCSII (hΔ : IsMCSIIS4 Δ) : IsMCSII Δ :=
  isMCSII_iff.mpr
    ⟨isConsistentII_iff.mpr fun hinc ↦ isConsistentIIS4_iff.mp hΔ.isConsistentIIS4
        (isInconsistentIIS4_iff.mpr fun C ↦ (isInconsistentII_iff.mp hinc C).derivesIIS4),
      fun _ hC ↦ hΔ.mem_of_derivesIIS4 hC.derivesIIS4, fun _ _ hor ↦ hΔ.or_mem_cases hor⟩
theorem IsMCSIIS4.not_mem_and_neg_mem (hΔ : IsMCSIIS4 Δ) (C : ModalWeakKleeneFormula P) :
    ¬ (C ∈ Δ ∧ C.neg ∈ Δ) := hΔ.isMCSII.not_mem_and_neg_mem C
theorem IsMCSIIS4.neg_neg_mem_iff (hΔ : IsMCSIIS4 Δ) : A.neg.neg ∈ Δ ↔ A ∈ Δ :=
  hΔ.isMCSII.neg_neg_mem_iff
theorem IsMCSIIS4.mem_or_iff (hΔ : IsMCSIIS4 Δ) :
    A.or B ∈ Δ ↔ (A ∈ Δ ∧ B ∈ Δ) ∨ (A ∈ Δ ∧ B.neg ∈ Δ) ∨ (A.neg ∈ Δ ∧ B ∈ Δ) :=
  hΔ.isMCSII.mem_or_iff
theorem IsMCSIIS4.mem_or_neg_mem_iff (hΔ : IsMCSIIS4 Δ) : A.or A.neg ∈ Δ ↔ A ∈ Δ ∨ A.neg ∈ Δ :=
  hΔ.isMCSII.mem_or_neg_mem_iff
/-- General Zorn–Lindenbaum extension lemma for `DerivesIIS4` over `P : Type u`. -/
theorem exists_isMCSIIS4_superset (h : ¬ DerivesIIS4 Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSIIS4 Λ ∧ ¬ DerivesIIS4 Λ A := by
  rcases zorn_lindenbaum DerivesIIS4 .hyp DerivesIIS4.mono DerivesIIS4.cut_insert .orE
    derivesIIS4_iff_exists_finset.mp h with ⟨Λ, hΓΛ, hnotΛ, hcl, hor⟩
  exact ⟨Λ, hΓΛ, ⟨isConsistentIIS4_iff_exists_not_derivesIIS4.mpr ⟨A, hnotΛ⟩, hcl, hor⟩, hnotΛ⟩
/-- Whenever `¬ DerivesIIS4 Γ A`, `Γ` extends to an `IsMCSIIS4` set `Λ ⊇ Γ` omitting `A`. -/
theorem exists_isMCSIIS4_superset_not_mem (h : ¬ DerivesIIS4 Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSIIS4 Λ ∧ A ∉ Λ :=
  let ⟨Λ, hΓΛ, hΛ, hnotΛ⟩ := exists_isMCSIIS4_superset h
  ⟨Λ, hΓΛ, hΛ, fun hA ↦ hnotΛ (.hyp hA)⟩
end ConsistencyIIS4Lemmas

/-! ### Soundness, Canonical $\mathsf{S4}$ Model--II, Truth Lemma, and Strong Completeness -/

/-- Pointed-model soundness of `DerivesIIS4` over any reflexive and transitive ($\mathsf{S4}$)
three-valued Kripke Model--II `(S, R, V)`. -/
theorem DerivesIIS4.satisfiesII {Γ : Set (ModalWeakKleeneFormula P)}
    {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ A) {S : Type w} {R : S → S → Prop}
    {V : S → P → Kleene3} (hM : IsModelII R V) (hr : Std.Refl R) (htr : IsTrans S R) {s : S}
    (hΓ : ∀ B ∈ Γ, B.SatisfiesII R V s) : A.SatisfiesII R V s := by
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
  | @boxI1S4 Γ' A _ ih =>
    have hall : ∀ t : S, R s t → A.SatisfiesII R V t := fun t hst ↦ ih fun D hD ↦ by
      rcases hD with ⟨B, hB, rfl⟩
      exact satisfiesII_box_of_trans htr hst (hΓ B.box (Set.mem_image_of_mem box hB))
    have hs : A.evalII R V s = .trueVal := satisfiesII_iff.mp (hall s (hr.refl s))
    exact satisfiesII_box.mpr ⟨by rw [hs]; decide, hall⟩
  | boxI2 _ ih => exact hM.satisfiesII_box_or_neg_self_of_or_neg_self (ih hΓ)
  | boxE _ ih => exact satisfiesII_of_box_of_refl hr (ih hΓ)
  | notOrI _ ih => exact satisfiesII_neg_or.mpr (satisfiesII_and.mp (ih hΓ))
  | notOrE _ ih => exact satisfiesII_and.mpr (satisfiesII_neg_or.mp (ih hΓ))
  | notAndI _ ih => exact satisfiesII_neg_and.mpr (ih hΓ)
  | notAndE _ ih => exact satisfiesII_neg_and.mp (ih hΓ)
  | notBoxI _ ih => exact satisfiesII_box_or_neg_box_iff.mpr (ih hΓ)
  | notBoxE _ ih => exact satisfiesII_box_or_neg_box_iff.mp (ih hΓ)

/-- Soundness of `DerivesIIS4`: `DerivesIIS4 Γ A → EntailsIIS4 Γ A`. -/
theorem DerivesIIS4.entailsIIS4 {Γ : Set (ModalWeakKleeneFormula P)}
    {A : ModalWeakKleeneFormula P} (h : DerivesIIS4 Γ A) : EntailsIIS4 Γ A :=
  entailsIIS4_iff.mpr fun _ _ _ _ hM hr htr _ hΓ ↦ h.satisfiesII hM hr htr hΓ

/-- Canonical world carrier for Case II $\mathsf{S4}$: the subtype of all `IsMCSIIS4` sets. -/
abbrev CanonicalWorldIIS4 (P : Type u) : Type u :=
  {Δ : Set (ModalWeakKleeneFormula P) // IsMCSIIS4 Δ}
/-- Canonical accessibility relation on `CanonicalWorldIIS4 P`. -/
def canonicalRelIIS4 (Δ Θ : CanonicalWorldIIS4 P) : Prop :=
  ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1
lemma canonicalRelIIS4_def (Δ Θ : CanonicalWorldIIS4 P) :
    canonicalRelIIS4 Δ Θ = ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := by rfl
@[simp, grind =] theorem canonicalRelIIS4_iff {Δ Θ : CanonicalWorldIIS4 P} :
    canonicalRelIIS4 Δ Θ ↔ ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := Iff.rfl
/-- Reflexivity of `canonicalRelIIS4` on `CanonicalWorldIIS4 P`, witnessed by rule `boxE`. -/
theorem refl_canonicalRelIIS4 : Std.Refl (canonicalRelIIS4 (P := P)) :=
  ⟨fun Δ _ hB ↦ Δ.2.mem_of_derivesIIS4 (.boxE (.hyp hB))⟩
/-- Transitivity of `canonicalRelIIS4`, witnessed by `DerivesIIS4.box_box`. -/
theorem trans_canonicalRelIIS4 : IsTrans (CanonicalWorldIIS4 P) canonicalRelIIS4 :=
  ⟨fun Δ _ _ h₁ h₂ B hB ↦ h₂ B <| h₁ B.box
    (Δ.2.mem_of_derivesIIS4 ((DerivesIIS4.box_box B).mono (Set.singleton_subset_iff.mpr hB)))⟩

private noncomputable def canonicalValAuxIIS4 (Δ : Set (ModalWeakKleeneFormula P)) (p : P) :
    Kleene3 :=
  @ite _ (var p ∈ Δ ∧ (var p).neg ∉ Δ) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ ∧ (var p).neg ∈ Δ) (Classical.propDecidable _) .falseVal .undef)
private lemma canonicalValAuxIIS4_eq_trueVal_iff {Δ : Set (ModalWeakKleeneFormula P)}
    (hΔ : IsMCSII Δ) {p : P} : canonicalValAuxIIS4 Δ p = .trueVal ↔ var p ∈ Δ := by
  dsimp [canonicalValAuxIIS4]; split_ifs with h₁ h₂
  · exact ⟨fun _ ↦ h₁.1, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun hp ↦ absurd hp h₂.1⟩
  · exact ⟨nofun, fun hp ↦ h₁ ⟨hp, fun hnp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩⟩⟩
private lemma canonicalValAuxIIS4_eq_falseVal_iff {Δ : Set (ModalWeakKleeneFormula P)}
    (hΔ : IsMCSII Δ) {p : P} : canonicalValAuxIIS4 Δ p = .falseVal ↔ (var p).neg ∈ Δ := by
  dsimp [canonicalValAuxIIS4]; split_ifs with h₁ h₂
  · exact ⟨nofun, fun hnp ↦ False.elim (h₁.2 hnp)⟩
  · exact ⟨fun _ ↦ h₂.2, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun hnp ↦ h₂ ⟨fun hp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩, hnp⟩⟩

/-- Canonical three-valued valuation on `CanonicalWorldIIS4 P`, assigning `.trueVal` when
`var p ∈ Δ.1`, `.falseVal` when `(var p).neg ∈ Δ.1`, and `.undef` otherwise. -/
noncomputable def canonicalValIIS4 (Δ : CanonicalWorldIIS4 P) (p : P) : Kleene3 :=
  @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef)
lemma canonicalValIIS4_def (Δ : CanonicalWorldIIS4 P) (p : P) :
    canonicalValIIS4 Δ p =
      @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
        (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal
          .undef) := by
  rfl
@[simp, grind =] theorem canonicalValIIS4_eq_trueVal_iff {Δ : CanonicalWorldIIS4 P} {p : P} :
    canonicalValIIS4 Δ p = .trueVal ↔ var p ∈ Δ.1 :=
  canonicalValAuxIIS4_eq_trueVal_iff Δ.2.isMCSII
@[simp, grind =] theorem canonicalValIIS4_eq_falseVal_iff {Δ : CanonicalWorldIIS4 P} {p : P} :
    canonicalValIIS4 Δ p = .falseVal ↔ (var p).neg ∈ Δ.1 :=
  canonicalValAuxIIS4_eq_falseVal_iff Δ.2.isMCSII
@[simp, grind =] theorem canonicalValIIS4_eq_undef_iff {Δ : CanonicalWorldIIS4 P} {p : P} :
    canonicalValIIS4 Δ p = .undef ↔ var p ∉ Δ.1 ∧ (var p).neg ∉ Δ.1 := by
  rw [← canonicalValIIS4_eq_trueVal_iff, ← canonicalValIIS4_eq_falseVal_iff]
  cases canonicalValIIS4 Δ p <;> simp

/-- Verification that the canonical $\mathsf{S4}$ Kripke model `(CanonicalWorldIIS4 P,
canonicalRelIIS4, canonicalValIIS4)` satisfies the Case II epistemic persistence condition
`IsModelII`, via `DerivesIIS4.boxI2`. -/
theorem isModelII_canonicalValIIS4 : IsModelII (canonicalRelIIS4 (P := P)) canonicalValIIS4 := by
  rw [isModelII_iff]
  intro Δ p hΔu Θ hR
  cases hΘ : canonicalValIIS4 Θ p with
  | undef => rfl
  | trueVal =>
    have hp : var p ∈ Θ.1 := canonicalValIIS4_eq_trueVal_iff.mp hΘ
    have hbox : ((var p).or (var p).neg).box ∈ Θ.1 :=
      Θ.2.mem_of_derivesIIS4 (.boxI2 (.hyp (Θ.2.mem_or_neg_mem_iff.mpr (Or.inl hp))))
    rcases Δ.2.mem_or_neg_mem_iff.mp (hR _ hbox) with hpΔ | hnpΔ
    · exact absurd hpΔ (canonicalValIIS4_eq_undef_iff.mp hΔu).1
    · exact absurd hnpΔ (canonicalValIIS4_eq_undef_iff.mp hΔu).2
  | falseVal =>
    have hnp : (var p).neg ∈ Θ.1 := canonicalValIIS4_eq_falseVal_iff.mp hΘ
    have hbox : ((var p).or (var p).neg).box ∈ Θ.1 :=
      Θ.2.mem_of_derivesIIS4 (.boxI2 (.hyp (Θ.2.mem_or_neg_mem_iff.mpr (Or.inr hnp))))
    rcases Δ.2.mem_or_neg_mem_iff.mp (hR _ hbox) with hpΔ | hnpΔ
    · exact absurd hpΔ (canonicalValIIS4_eq_undef_iff.mp hΔu).1
    · exact absurd hnpΔ (canonicalValIIS4_eq_undef_iff.mp hΔu).2

private lemma exists_canonicalRelIIS4_not_mem_of_box_not_mem {Δ : CanonicalWorldIIS4 P}
    {D : ModalWeakKleeneFormula P} (h : D.box ∉ Δ.1) :
    ∃ Θ : CanonicalWorldIIS4 P, canonicalRelIIS4 Δ Θ ∧ D ∉ Θ.1 := by
  have hnot : ¬ DerivesIIS4 (box '' {C : ModalWeakKleeneFormula P | C.box ∈ Δ.1}) D := fun hd ↦
    h <| Δ.2.mem_of_derivesIIS4
      ((DerivesIIS4.boxI1S4 hd).mono (by rintro _ ⟨C, hC, rfl⟩; exact hC))
  rcases exists_isMCSIIS4_superset_not_mem hnot with ⟨Θ₀, hsub, hΘ₀, hDnot⟩
  exact ⟨⟨Θ₀, hΘ₀⟩, fun B hB ↦ hΘ₀.mem_of_derivesIIS4
    (.boxE (.hyp (hsub (Set.mem_image_of_mem _ hB)))), hDnot⟩

/-- Simultaneous canonical Truth Lemma for Case II $\mathsf{S4}$ (`DerivesIIS4`). -/
theorem evalII_canonicalValIIS4_eq_trueVal_iff_and_neg (B : ModalWeakKleeneFormula P)
    (Δ : CanonicalWorldIIS4 P) :
    (B.evalII canonicalRelIIS4 canonicalValIIS4 Δ = .trueVal ↔ B ∈ Δ.1) ∧
      (B.neg.evalII canonicalRelIIS4 canonicalValIIS4 Δ = .trueVal ↔ B.neg ∈ Δ.1) := by
  induction B generalizing Δ with
  | var p =>
    exact ⟨by rw [evalII_var, canonicalValIIS4_eq_trueVal_iff], by
      rw [evalII_neg, evalII_var, Kleene3.wkNeg_eq_trueVal_iff, canonicalValIIS4_eq_falseVal_iff]⟩
  | neg C ih =>
    exact ⟨(ih Δ).2, by
      rw [evalII_neg, evalII_neg, Kleene3.wkNeg_wkNeg, (ih Δ).1, Δ.2.neg_neg_mem_iff]⟩
  | and C D ihC ihD =>
    refine ⟨?_, ?_⟩
    · rw [evalII_and, Kleene3.wkAnd_eq_trueVal_iff, (ihC Δ).1, (ihD Δ).1]
      exact ⟨fun ⟨hC, hD⟩ ↦ Δ.2.mem_of_derivesIIS4 (.andI (.hyp hC) (.hyp hD)),
        fun hCD ↦ ⟨Δ.2.mem_of_derivesIIS4 (.andE1 (.hyp hCD)),
          Δ.2.mem_of_derivesIIS4 (.andE2 (.hyp hCD))⟩⟩
    · rw [← satisfiesII_iff, satisfiesII_neg_and, satisfiesII_or_iff_cases]
      simp only [satisfiesII_neg_neg]
      simp only [satisfiesII_iff, (ihC Δ).1, (ihC Δ).2, (ihD Δ).1, (ihD Δ).2]
      have hdm : (C.and D).neg ∈ Δ.1 ↔ C.neg.or D.neg ∈ Δ.1 :=
        ⟨fun h ↦ Δ.2.mem_of_derivesIIS4 (.notAndE (.hyp h)),
          fun h ↦ Δ.2.mem_of_derivesIIS4 (.notAndI (.hyp h))⟩
      rw [hdm, Δ.2.mem_or_iff, Δ.2.neg_neg_mem_iff, Δ.2.neg_neg_mem_iff]
  | or C D ihC ihD =>
    refine ⟨by rw [← satisfiesII_iff, satisfiesII_or_iff_cases]; simp only [satisfiesII_iff,
      (ihC Δ).1, (ihC Δ).2, (ihD Δ).1, (ihD Δ).2, Δ.2.mem_or_iff], ?_⟩
    rw [← satisfiesII_iff, satisfiesII_neg_or, satisfiesII_iff, satisfiesII_iff,
      (ihC Δ).2, (ihD Δ).2]
    exact ⟨fun ⟨hCn, hDn⟩ ↦ Δ.2.mem_of_derivesIIS4 (.notOrI (.andI (.hyp hCn) (.hyp hDn))),
      fun h ↦ ⟨Δ.2.mem_of_derivesIIS4 (.andE1 (.notOrE (.hyp h))),
        Δ.2.mem_of_derivesIIS4 (.andE2 (.notOrE (.hyp h)))⟩⟩
  | box C ih =>
    have hdef_iff : (C.or C.neg).SatisfiesII canonicalRelIIS4 canonicalValIIS4 Δ ↔
        C.or C.neg ∈ Δ.1 := by
      rw [satisfiesII_or_neg_self_iff, ← satisfiesII_or_satisfiesII_neg_iff, satisfiesII_iff,
        satisfiesII_iff, (ih Δ).1, (ih Δ).2, Δ.2.mem_or_neg_mem_iff]
    refine ⟨?_, ?_⟩
    · rw [← satisfiesII_iff, satisfiesII_box_iff_or_neg_self, hdef_iff]
      simp only [satisfiesII_iff, fun Θ ↦ (ih Θ).1]
      refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hbox ↦ ?_⟩
      · by_contra hnot
        rcases exists_canonicalRelIIS4_not_mem_of_box_not_mem hnot with ⟨Θ, hR, hCnot⟩
        exact hCnot (hall Θ hR)
      · exact ⟨Δ.2.mem_of_derivesIIS4
            (.notBoxE (.hyp (Δ.2.mem_or_neg_mem_iff.mpr (Or.inl hbox)))),
          fun Θ hR ↦ hR C hbox⟩
    · rw [← satisfiesII_iff, satisfiesII_neg_box_iff_or]
      simp only [satisfiesII_iff, fun Θ ↦ (ih Θ).1, (ih Δ).2]
      refine ⟨fun ⟨hC_or, Θ, hR, hCnot⟩ ↦ ?_, fun hneg ↦ ?_⟩
      · have hdef : C.or C.neg ∈ Δ.1 := Δ.2.mem_or_neg_mem_iff.mpr hC_or
        rcases Δ.2.mem_or_neg_mem_iff.mp (Δ.2.mem_of_derivesIIS4 (.notBoxI (.hyp hdef))) with
          hbox | hneg
        · exact False.elim (hCnot (hR C hbox))
        · exact hneg
      · have hdef : C.or C.neg ∈ Δ.1 :=
          Δ.2.mem_of_derivesIIS4 (.notBoxE (.hyp (Δ.2.mem_or_neg_mem_iff.mpr (Or.inr hneg))))
        have hbox_not : C.box ∉ Δ.1 := fun hbox ↦ Δ.2.not_mem_and_neg_mem C.box ⟨hbox, hneg⟩
        rcases exists_canonicalRelIIS4_not_mem_of_box_not_mem hbox_not with ⟨Θ, hR, hCnot⟩
        exact ⟨Δ.2.mem_or_neg_mem_iff.mp hdef, Θ, hR, hCnot⟩

section CompletenessIIS4
variable {Γ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
  {Δ : CanonicalWorldIIS4 P}
theorem evalII_canonicalValIIS4_eq_trueVal_iff :
    B.evalII canonicalRelIIS4 canonicalValIIS4 Δ = .trueVal ↔ B ∈ Δ.1 :=
  (evalII_canonicalValIIS4_eq_trueVal_iff_and_neg B Δ).1
/-- Canonical Truth Lemma (`SatisfiesII` form) for Case II $\mathsf{S4}$. -/
theorem satisfiesII_canonicalValIIS4_iff :
    B.SatisfiesII canonicalRelIIS4 canonicalValIIS4 Δ ↔ B ∈ Δ.1 :=
  satisfiesII_iff.trans evalII_canonicalValIIS4_eq_trueVal_iff
theorem evalII_canonicalValIIS4_eq_falseVal_iff :
    B.evalII canonicalRelIIS4 canonicalValIIS4 Δ = .falseVal ↔ B.neg ∈ Δ.1 := by
  rw [← Kleene3.wkNeg_eq_trueVal_iff, ← evalII_neg]
  exact (evalII_canonicalValIIS4_eq_trueVal_iff_and_neg B Δ).2
theorem evalII_canonicalValIIS4_eq_undef_iff :
    B.evalII canonicalRelIIS4 canonicalValIIS4 Δ = .undef ↔ B ∉ Δ.1 ∧ B.neg ∉ Δ.1 := by
  rw [← evalII_canonicalValIIS4_eq_trueVal_iff, ← evalII_canonicalValIIS4_eq_falseVal_iff]
  cases B.evalII canonicalRelIIS4 canonicalValIIS4 Δ <;> simp
/-- Strong completeness of `DerivesIIS4`: `EntailsIIS4 Γ A → DerivesIIS4 Γ A`. -/
theorem derivesIIS4_of_entailsIIS4 (h : EntailsIIS4 Γ A) : DerivesIIS4 Γ A := by
  by_contra hnot
  rcases exists_isMCSIIS4_superset_not_mem hnot with ⟨Λ, hΓΛ, hΛ, hAnot⟩
  exact hAnot <| satisfiesII_canonicalValIIS4_iff.mp <|
    h.satisfiesII isModelII_canonicalValIIS4 refl_canonicalRelIIS4.refl
      trans_canonicalRelIIS4.trans (s := (⟨Λ, hΛ⟩ : CanonicalWorldIIS4 P)) fun _ hC ↦
        satisfiesII_canonicalValIIS4_iff.mpr (hΓΛ hC)
/-- Soundness and strong completeness of `DerivesIIS4` over $\mathsf{S4}$ Kripke models--II:
`DerivesIIS4 Γ A ↔ EntailsIIS4 Γ A`. -/
theorem derivesIIS4_iff_entailsIIS4 : DerivesIIS4 Γ A ↔ EntailsIIS4 Γ A :=
  ⟨DerivesIIS4.entailsIIS4, derivesIIS4_of_entailsIIS4⟩
/-- Semantic entailment compactness for Case II $\mathsf{S4}$. -/
theorem entailsIIS4_iff_exists_finset :
    EntailsIIS4 Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
      (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ EntailsIIS4 (↑Γ₀) A := by
  simp_rw [← derivesIIS4_iff_entailsIIS4]; exact derivesIIS4_iff_exists_finset
end CompletenessIIS4

/-- No modal formula is derivable from `∅` in Case II $\mathsf{S4}$ (`DerivesIIS4`). -/
theorem not_derivesIIS4_empty (A : ModalWeakKleeneFormula P) : ¬ DerivesIIS4 ∅ A :=
  fun h ↦ not_entailsIIS4_empty A h.entailsIIS4
/-- Over a nonempty variable carrier `P`, `∅` is syntactically consistent in `DerivesIIS4`. -/
theorem isConsistentIIS4_empty [Nonempty P] :
    IsConsistentIIS4 (∅ : Set (ModalWeakKleeneFormula P)) :=
  let ⟨p₀⟩ := ‹Nonempty P›
  isConsistentIIS4_iff_exists_not_derivesIIS4.mpr ⟨var p₀, not_derivesIIS4_empty (var p₀)⟩
/-- Over a nonempty variable carrier `P`, `∅` is a maximal consistent set in `DerivesIIS4`. -/
theorem isMCSIIS4_empty [Nonempty P] : IsMCSIIS4 (∅ : Set (ModalWeakKleeneFormula P)) :=
  ⟨isConsistentIIS4_empty, fun A hA ↦ False.elim (not_derivesIIS4_empty A hA), by simp⟩

/-! ### Separation and Non-Degenerate $\mathsf{S4}$ Model--II Witnesses -/

/-- Unlike non-reflexive `DerivesII`, a boxed contradiction `□(p ∧ ¬p)` derives `□q` in
`DerivesIIS4` for every `p q : P`, via reflexivity elimination `boxE` and `efq`. -/
theorem derivesIIS4_box_of_box_contradiction (p q : P) :
    DerivesIIS4 {((var p).and (var p).neg).box} (var q).box :=
  have hcon : DerivesIIS4 {((var p).and (var p).neg).box} ((var p).and (var p).neg) :=
    .boxE (.hyp rfl)
  .efq (.andE1 hcon) (.andE2 hcon)

/-- Reflexivity elimination `□p ⊢ p` holds in `DerivesIIS4`, separating `DerivesIIS4` from
`DerivesII`. -/
theorem derivesIIS4_self_of_box (p : P) : DerivesIIS4 {(var p).box} (var p) :=
  .boxE (.hyp rfl)

/-- Necessitation `p ⊢ □p` is unprovable in `DerivesIIS4`. -/
theorem not_derivesIIS4_box_of_self (p : P) : ¬ DerivesIIS4 {var p} (var p).box := by
  intro hd
  let R : Bool → Bool → Prop := fun a b ↦ a ≤ b
  let V : Bool → P → Kleene3 := fun b _ ↦ bif b then .falseVal else .trueVal
  have hM : IsModelII R V := by
    rw [isModelII_iff]
    intro s _ hsu _ _
    cases s <;> simp [V] at hsu
  have hbox : ((var p).box).SatisfiesII R V false :=
    hd.satisfiesII hM ⟨Bool.le_refl⟩ ⟨fun _ _ _ ↦ Bool.le_trans⟩ fun B hB ↦ by
      rw [hB]; simp [V]
  have hp : (var p).SatisfiesII R V true := (satisfiesII_box.mp hbox).2 true (by decide)
  rw [satisfiesII_var] at hp
  simp [V] at hp

/-- Non-degenerate two-world reflexive-transitive ($\mathsf{S4}$) Kripke Model--II witness:
under `false ≤ true` on `Bool`, `IsModelII`, `Std.Refl`, and `IsTrans` jointly hold, `□q` is
satisfied at both worlds, and `p` holds at `false` while `□p` fails at `false`. -/
theorem exists_nontrivial_isModelII_s4 {p q : P} (hpq : p ≠ q) :
    ∃ (S : Type) (R : S → S → Prop) (V : S → P → Kleene3) (w₀ w₁ : S),
      w₀ ≠ w₁ ∧ R w₀ w₁ ∧ IsModelII R V ∧ Std.Refl R ∧ IsTrans S R ∧
        V w₀ p = .trueVal ∧ V w₁ p = .falseVal ∧ V w₀ q = .trueVal ∧ V w₁ q = .trueVal ∧
        (var q).box.SatisfiesII R V w₀ ∧ (var q).box.SatisfiesII R V w₁ ∧
        (var p).SatisfiesII R V w₀ ∧ ¬ (var p).box.SatisfiesII R V w₀ := by
  classical
  let R : Bool → Bool → Prop := fun a b ↦ a ≤ b
  let V : Bool → P → Kleene3 := fun b r ↦
    if r = p then (bif b then .falseVal else .trueVal)
    else if r = q then .trueVal else .undef
  have hM : IsModelII R V := by
    rw [isModelII_iff]
    intro s r hsu t _
    by_cases hrp : r = p
    · subst hrp; cases s <;> simp [V] at hsu
    · by_cases hrq : r = q
      · subst hrq; simp [V, hpq.symm] at hsu
      · simp [V, hrp, hrq]
  have hr : Std.Refl R := ⟨fun a ↦ Bool.le_refl a⟩
  have htr : IsTrans Bool R := ⟨fun _ _ _ h₁ h₂ ↦ Bool.le_trans h₁ h₂⟩
  have hq0 : V false q = .trueVal := by simp [V, hpq.symm]
  have hq1 : V true q = .trueVal := by simp [V, hpq.symm]
  have hboxq : ∀ s : Bool, (var q).box.SatisfiesII R V s := fun s ↦ by
    rw [satisfiesII_box]
    refine ⟨?_, fun t _ ↦ by cases t <;> simp [hq0, hq1]⟩
    cases s <;> simp [hq0, hq1]
  have hnpbox : ¬ (var p).box.SatisfiesII R V false := fun h ↦ by
    have ht := (satisfiesII_box.mp h).2 true (by decide)
    rw [satisfiesII_var] at ht
    simp [V] at ht
  refine ⟨Bool, R, V, false, true, by decide, by decide, hM, hr, htr, by simp [V],
    by simp [V], hq0, hq1, hboxq false, hboxq true, by simp [V], hnpbox⟩

end ModalWeakKleeneFormula

end Papers.arxiv_2209_13079
