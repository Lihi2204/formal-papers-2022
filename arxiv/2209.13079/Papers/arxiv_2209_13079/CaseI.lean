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
# Case I (Deontic) Three-Valued Modal Logic: Natural Deduction, Completeness, and S4 Extension

Natural deduction proof systems, syntactic compactness, Zorn–Lindenbaum extension, canonical
Kripke models, simultaneous Truth Lemmas, and soundness and strong completeness for Case I
deontic-temporal three-valued modal Weak Kleene logic ($\mathsf{S3VML\text{--}I}$) and its
reflexive-transitive $\mathsf{S4}$ extension over `P : Type u`:
- Natural deduction `DerivesI` ($\mathsf{S3VML\text{--}I}$), propositional lifting
  (`DerivesI.of_weakKleene`), compactness (`derivesI_iff_exists_finset`), consistency and maximal
  consistent sets (`IsInconsistentI`, `IsConsistentI`, `IsMCSI`), and Zorn–Lindenbaum extension
  (`exists_isMCSI_superset`, `exists_isMCSI_superset_not_mem`).
- Soundness (`DerivesI.satisfiesI`, `DerivesI.entailsI`), canonical three-valued Kripke model
  (`CanonicalWorldI`, `canonicalRelI`, `canonicalValI`), Truth Lemma and strong completeness
  (`evalI_canonicalValI_eq_trueVal_iff_and_neg`, `satisfiesI_canonicalValI_iff`,
  `derivesI_of_entailsI`, `derivesI_iff_entailsI`), emptiness (`not_derivesI_empty`,
  `isMCSI_empty`), and separations (`derivesI_box_of_box_contradiction`,
  `not_derivesI_box_or_neg_of_or_neg`, `not_derivesI_self_of_box`).
- Three-valued $\mathsf{S4}$ natural deduction `DerivesIS4` (`boxIS4`, `boxE`,
  `DerivesIS4.box_box`), canonical $\mathsf{S4}$ frame laws (`refl_canonicalRelIS4`,
  `trans_canonicalRelIS4`), and $\mathsf{S4}$ completeness (`derivesIS4_iff_entailsIS4`).

## Main declarations

- `ModalWeakKleeneFormula.DerivesI`, `ModalWeakKleeneFormula.DerivesI.of_weakKleene`,
  `ModalWeakKleeneFormula.derivesI_iff_exists_finset`, `ModalWeakKleeneFormula.IsConsistentI`,
  `ModalWeakKleeneFormula.IsMCSI`, `ModalWeakKleeneFormula.exists_isMCSI_superset`.
- `ModalWeakKleeneFormula.DerivesI.entailsI`, `ModalWeakKleeneFormula.CanonicalWorldI`,
  `ModalWeakKleeneFormula.canonicalRelI`, `ModalWeakKleeneFormula.canonicalValI`,
  `ModalWeakKleeneFormula.satisfiesI_canonicalValI_iff`,
  `ModalWeakKleeneFormula.derivesI_of_entailsI`, `ModalWeakKleeneFormula.derivesI_iff_entailsI`,
  `ModalWeakKleeneFormula.derivesI_box_of_box_contradiction`,
  `ModalWeakKleeneFormula.not_derivesI_box_or_neg_of_or_neg`,
  `ModalWeakKleeneFormula.not_derivesI_self_of_box`.
- `ModalWeakKleeneFormula.DerivesIS4`, `ModalWeakKleeneFormula.DerivesIS4.box_box`,
  `ModalWeakKleeneFormula.derivesIS4_iff_exists_finset`, `ModalWeakKleeneFormula.IsMCSIS4`,
  `ModalWeakKleeneFormula.CanonicalWorldIS4`, `ModalWeakKleeneFormula.refl_canonicalRelIS4`,
  `ModalWeakKleeneFormula.trans_canonicalRelIS4`,
  `ModalWeakKleeneFormula.derivesIS4_iff_entailsIS4`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec.caseI}`, `\label{def.semI}`: `DerivesI`, `DerivesI.of_weakKleene`,
  `derivesI_iff_exists_finset`, `IsInconsistentI`, `IsConsistentI`, `IsMCSI`,
  `exists_isMCSI_superset`, `exists_isMCSI_superset_not_mem`, `DerivesIS4`,
  `DerivesIS4.box_box`, `derivesIS4_iff_exists_finset`, `IsInconsistentIS4`, `IsConsistentIS4`,
  `IsMCSIS4`, `exists_isMCSIS4_superset_not_mem`, `DerivesIS4.entailsIS4`, `CanonicalWorldIS4`,
  `canonicalRelIS4`, `refl_canonicalRelIS4`, `trans_canonicalRelIS4`, `canonicalValIS4`,
  `satisfiesI_canonicalValIS4_iff`, `derivesIS4_of_entailsIS4`, `derivesIS4_iff_entailsIS4`.
- `\label{th.soundI}`: `DerivesI.satisfiesI`, `DerivesI.entailsI`.
- `\label{th.compI}`: `CanonicalWorldI`, `canonicalRelI`, `canonicalValI`,
  `evalI_canonicalValI_eq_trueVal_iff_and_neg`, `satisfiesI_canonicalValI_iff`,
  `derivesI_of_entailsI`, `derivesI_iff_entailsI`, `entailsI_iff_exists_finset`,
  `not_derivesI_empty`, `isConsistentI_empty`, `isMCSI_empty`.

## Formalization Notes

None.
-/

@[expose] public section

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

/-! ### Natural Deduction System $\mathsf{S3VML\text{--}I}$, Compactness, and Lindenbaum Lemma -/

/-- Natural deduction proof system $\Gamma \vdash_{\mathtt{I}} A$ ($\mathsf{S3VML\text{--}I}$) for
Case I deontic three-valued modal Weak Kleene logic, extending Petrukhin's propositional Weak
Kleene rules with modal necessitation `boxI` and modal definedness rules `notBoxI`, `notBoxE`. -/
inductive DerivesI : Set (ModalWeakKleeneFormula P) → ModalWeakKleeneFormula P → Prop where
  /-- Assumption rule: any formula `A ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ A} (h : A ∈ Γ) : DerivesI Γ A
  /-- Simultaneous assumption-grafting (structural cut). -/
  | subst {Γ Δ B} (hΔ : DerivesI Δ B) (hΓ : ∀ C ∈ Δ, DerivesI Γ C) : DerivesI Γ B
  /-- Explosion (`EFQ`): from `A` and `¬A`, derive any formula `B`. -/
  | efq {Γ A B} (h : DerivesI Γ A) (hn : DerivesI Γ A.neg) : DerivesI Γ B
  /-- Double-negation introduction (`¬¬I`): from `A`, derive `¬¬A`. -/
  | notNotI {Γ A} (h : DerivesI Γ A) : DerivesI Γ A.neg.neg
  /-- Double-negation elimination (`¬¬E`): from `¬¬A`, derive `A`. -/
  | notNotE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesI Γ A.neg.neg) : DerivesI Γ A
  /-- First guarded disjunction introduction (`∨I₁`): from `¬A ∧ B`, derive `A ∨ B`. -/
  | orI1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.neg.and B)) : DerivesI Γ (A.or B)
  /-- Second guarded disjunction introduction (`∨I₂`): from `A ∧ ¬B`, derive `A ∨ B`. -/
  | orI2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.and B.neg)) : DerivesI Γ (A.or B)
  /-- Third guarded disjunction introduction (`∨I₃`): from `A ∧ B`, derive `A ∨ B`. -/
  | orI3 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.and B)) : DerivesI Γ (A.or B)
  /-- Three-branch disjunction elimination (`∨E`) discharging `A ∧ B`, `A ∧ ¬B`, and `¬A ∧ B`. -/
  | orE {Γ} {A B C : ModalWeakKleeneFormula P} (hor : DerivesI Γ (A.or B))
      (h₁ : DerivesI (insert (A.and B) Γ) C) (h₂ : DerivesI (insert (A.and B.neg) Γ) C)
      (h₃ : DerivesI (insert (A.neg.and B) Γ) C) : DerivesI Γ C
  /-- Conjunction introduction (`∧I`): from `A` and `B`, derive `A ∧ B`. -/
  | andI {Γ A B} (hA : DerivesI Γ A) (hB : DerivesI Γ B) : DerivesI Γ (A.and B)
  /-- Left conjunction elimination (`∧E₁`): from `A ∧ B`, derive `A`. -/
  | andE1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.and B)) : DerivesI Γ A
  /-- Right conjunction elimination (`∧E₂`): from `A ∧ B`, derive `B`. -/
  | andE2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.and B)) : DerivesI Γ B
  /-- Modal necessitation (`□I`): from `Γ ⊢_I A`, derive `(box '' Γ) ⊢_I □A`. -/
  | boxI {Γ A} (h : DerivesI Γ A) : DerivesI (box '' Γ) A.box
  /-- Negated disjunction introduction (`¬∨I`): from `¬A ∧ ¬B`, derive `¬(A ∨ B)`. -/
  | notOrI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.neg.and B.neg)) :
      DerivesI Γ (A.or B).neg
  /-- Negated disjunction elimination (`¬∨E`): from `¬(A ∨ B)`, derive `¬A ∧ ¬B`. -/
  | notOrE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.or B).neg) :
      DerivesI Γ (A.neg.and B.neg)
  /-- Negated conjunction introduction (`¬∧I`): from `¬A ∨ ¬B`, derive `¬(A ∧ B)`. -/
  | notAndI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.neg.or B.neg)) :
      DerivesI Γ (A.and B).neg
  /-- Negated conjunction elimination (`¬∧E`): from `¬(A ∧ B)`, derive `¬A ∨ ¬B`. -/
  | notAndE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.and B).neg) :
      DerivesI Γ (A.neg.or B.neg)
  /-- Modal definedness introduction (`¬□I`): from `□(A ∨ ¬A)`, derive `□A ∨ ¬□A`. -/
  | notBoxI {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.or A.neg).box) :
      DerivesI Γ (A.box.or A.box.neg)
  /-- Modal definedness elimination (`¬□E`): from `□A ∨ ¬□A`, derive `□(A ∨ ¬A)`. -/
  | notBoxE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesI Γ (A.box.or A.box.neg)) :
      DerivesI Γ (A.or A.neg).box

section DerivesIMeta
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
theorem DerivesI.mono (hsub : Γ ⊆ Δ) (h : DerivesI Γ A) : DerivesI Δ A :=
  .subst h fun _ hC ↦ .hyp (hsub hC)
theorem DerivesI.cut_insert (hA : DerivesI Γ A) (hB : DerivesI (insert A Γ) B) : DerivesI Γ B :=
  .subst hB fun _ hC ↦ (Set.mem_insert_iff.mp hC).elim (fun hEq ↦ hEq ▸ hA) .hyp
theorem derivesI_setOf_derivesI_iff : DerivesI {C | DerivesI Γ C} A ↔ DerivesI Γ A :=
  ⟨fun h ↦ .subst h fun _ hC ↦ hC, fun h ↦ .hyp h⟩

/-- Syntactic compactness of $\mathsf{S3VML\text{--}I}$ (`DerivesI`). -/
theorem derivesI_iff_exists_finset : DerivesI Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
    (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ DerivesI (↑Γ₀) A := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp _ C hC => exact ⟨{C}, by simpa using hC, .hyp (by simp)⟩
  | subst _ _ ihΔ ihΓ => exact finset_of_subst DerivesI .subst DerivesI.mono ihΔ ihΓ
  | efq _ _ ih₁ ih₂ => exact finset_of_binary DerivesI DerivesI.mono .efq ih₁ ih₂
  | notNotI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotI d₀⟩
  | notNotE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotE d₀⟩
  | orI1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI1 d₀⟩
  | orI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI2 d₀⟩
  | orI3 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI3 d₀⟩
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    exact finset_of_orE DerivesI .orE DerivesI.mono ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact finset_of_binary DerivesI DerivesI.mono .andI ih₁ ih₂
  | andE1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE1 d₀⟩
  | andE2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE2 d₀⟩
  | boxI _ ih =>
    rcases ih with ⟨Γ₀, h₀, d₀⟩
    exact ⟨Γ₀.image box, by rw [Finset.coe_image]; exact Set.image_mono h₀,
      by rw [Finset.coe_image]; exact .boxI d₀⟩
  | notOrI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrI d₀⟩
  | notOrE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrE d₀⟩
  | notAndI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndI d₀⟩
  | notAndE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndE d₀⟩
  | notBoxI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxI d₀⟩
  | notBoxE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxE d₀⟩
end DerivesIMeta

/-- Every propositional Weak Kleene derivation lifts along `ofPropositional` into `DerivesI`. -/
theorem DerivesI.of_weakKleene {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : WeakKleeneFormula.Derives Γ A) :
    DerivesI (ofPropositional '' Γ) (ofPropositional A) := by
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

/-- Syntactic inconsistency in $\mathsf{S3VML\text{--}I}$ (`DerivesI`). -/
def IsInconsistentI (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ∀ A, DerivesI Γ A
lemma isInconsistentI_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsInconsistentI Γ = ∀ A, DerivesI Γ A := rfl
/-- Syntactic consistency in $\mathsf{S3VML\text{--}I}$ (`DerivesI`). -/
def IsConsistentI (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ¬ IsInconsistentI Γ
lemma isConsistentI_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsConsistentI Γ = ¬ IsInconsistentI Γ := rfl
/-- Maximal consistent set (`IsMCSI`) in $\mathsf{S3VML\text{--}I}$: syntactically consistent,
deductively closed under `DerivesI`, and three-branch disjunctively saturated. -/
def IsMCSI (Δ : Set (ModalWeakKleeneFormula P)) : Prop :=
  IsConsistentI Δ ∧ (∀ A, DerivesI Δ A → A ∈ Δ) ∧
    ∀ A B : ModalWeakKleeneFormula P,
      A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ
lemma isMCSI_def (Δ : Set (ModalWeakKleeneFormula P)) :
    IsMCSI Δ = (IsConsistentI Δ ∧ (∀ A, DerivesI Δ A → A ∈ Δ) ∧ ∀ A B : ModalWeakKleeneFormula P,
      A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ) := rfl

section ConsistencyILemmas
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem isInconsistentI_iff : IsInconsistentI Γ ↔ ∀ C, DerivesI Γ C := Iff.rfl
@[simp, grind =] theorem isConsistentI_iff : IsConsistentI Γ ↔ ¬ IsInconsistentI Γ := Iff.rfl
theorem isConsistentI_iff_exists_not_derivesI : IsConsistentI Γ ↔ ∃ C, ¬ DerivesI Γ C := by
  rw [isConsistentI_iff, isInconsistentI_iff]; push Not; rfl
@[grind =] theorem isMCSI_iff : IsMCSI Δ ↔ IsConsistentI Δ ∧ (∀ C, DerivesI Δ C → C ∈ Δ) ∧
    ∀ C D : ModalWeakKleeneFormula P,
      C.or D ∈ Δ → C.and D ∈ Δ ∨ C.and D.neg ∈ Δ ∨ C.neg.and D ∈ Δ := Iff.rfl
theorem IsMCSI.isConsistentI (hΔ : IsMCSI Δ) : IsConsistentI Δ := hΔ.1
theorem IsMCSI.mem_of_derivesI (hΔ : IsMCSI Δ) (h : DerivesI Δ A) : A ∈ Δ := hΔ.2.1 A h
theorem IsMCSI.or_mem_cases (hΔ : IsMCSI Δ) (h : A.or B ∈ Δ) :
    A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ := hΔ.2.2 A B h
theorem IsMCSI.not_mem_and_neg_mem (hΔ : IsMCSI Δ) (C : ModalWeakKleeneFormula P) :
    ¬ (C ∈ Δ ∧ C.neg ∈ Δ) := fun ⟨hC, hnC⟩ ↦
  isConsistentI_iff.mp hΔ.isConsistentI (isInconsistentI_iff.mpr fun _ ↦ .efq (.hyp hC) (.hyp hnC))
theorem IsMCSI.neg_neg_mem_iff (hΔ : IsMCSI Δ) : A.neg.neg ∈ Δ ↔ A ∈ Δ :=
  ⟨fun h ↦ hΔ.mem_of_derivesI (.notNotE (.hyp h)), fun h ↦ hΔ.mem_of_derivesI (.notNotI (.hyp h))⟩
theorem IsMCSI.mem_or_iff (hΔ : IsMCSI Δ) :
    A.or B ∈ Δ ↔ (A ∈ Δ ∧ B ∈ Δ) ∨ (A ∈ Δ ∧ B.neg ∈ Δ) ∨ (A.neg ∈ Δ ∧ B ∈ Δ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases hΔ.or_mem_cases h with h₁ | h₂ | h₃
    · exact Or.inl ⟨hΔ.mem_of_derivesI (.andE1 (.hyp h₁)), hΔ.mem_of_derivesI (.andE2 (.hyp h₁))⟩
    · exact Or.inr (Or.inl ⟨hΔ.mem_of_derivesI (.andE1 (.hyp h₂)),
        hΔ.mem_of_derivesI (.andE2 (.hyp h₂))⟩)
    · exact Or.inr (Or.inr ⟨hΔ.mem_of_derivesI (.andE1 (.hyp h₃)),
        hΔ.mem_of_derivesI (.andE2 (.hyp h₃))⟩)
  · rcases h with ⟨hA, hB⟩ | ⟨hA, hBn⟩ | ⟨hAn, hB⟩
    · exact hΔ.mem_of_derivesI (.orI3 (.andI (.hyp hA) (.hyp hB)))
    · exact hΔ.mem_of_derivesI (.orI2 (.andI (.hyp hA) (.hyp hBn)))
    · exact hΔ.mem_of_derivesI (.orI1 (.andI (.hyp hAn) (.hyp hB)))
theorem IsMCSI.mem_or_neg_mem_iff (hΔ : IsMCSI Δ) : A.or A.neg ∈ Δ ↔ A ∈ Δ ∨ A.neg ∈ Δ := by
  rw [hΔ.mem_or_iff, hΔ.neg_neg_mem_iff]
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ Or.inl h₁.1) (fun h₂ ↦ h₂.elim (fun h₃ ↦ Or.inl h₃.1)
    (fun h₄ ↦ Or.inr h₄.1)), fun h ↦ h.elim (fun hA ↦ Or.inr (Or.inl ⟨hA, hA⟩))
    (fun hnA ↦ Or.inr (Or.inr ⟨hnA, hnA⟩))⟩
/-- General Zorn–Lindenbaum extension lemma for $\mathsf{S3VML\text{--}I}$ over `P : Type u`. -/
theorem exists_isMCSI_superset (h : ¬ DerivesI Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSI Λ ∧ ¬ DerivesI Λ A := by
  rcases zorn_lindenbaum DerivesI .hyp DerivesI.mono DerivesI.cut_insert .orE
    derivesI_iff_exists_finset.mp h with ⟨Λ, hΓΛ, hnotΛ, hcl, hor⟩
  exact ⟨Λ, hΓΛ, ⟨isConsistentI_iff_exists_not_derivesI.mpr ⟨A, hnotΛ⟩, hcl, hor⟩, hnotΛ⟩
/-- Whenever `¬ DerivesI Γ A`, `Γ` extends to an `IsMCSI` set `Λ ⊇ Γ` omitting `A`. -/
theorem exists_isMCSI_superset_not_mem (h : ¬ DerivesI Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSI Λ ∧ A ∉ Λ :=
  let ⟨Λ, hΓΛ, hΛ, hnotΛ⟩ := exists_isMCSI_superset h; ⟨Λ, hΓΛ, hΛ, fun hA ↦ hnotΛ (.hyp hA)⟩
end ConsistencyILemmas

/-! ### Soundness, Canonical Model, Truth Lemma, and Strong Completeness for Case I -/

/-- Pointed-model soundness of `DerivesI` over any three-valued Kripke model `(S, R, V)`. -/
theorem DerivesI.satisfiesI {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesI Γ A) {S : Type w} {R : S → S → Prop} {V : S → P → Kleene3} {s : S}
    (hΓ : ∀ B ∈ Γ, B.SatisfiesI R V s) : A.SatisfiesI R V s := by
  induction h generalizing s with
  | hyp hA => exact hΓ _ hA
  | subst _ _ ihΔ ihΓ => exact ihΔ fun C hC ↦ ihΓ C hC hΓ
  | efq _ _ ih₁ ih₂ => exact False.elim (not_satisfiesI_and_satisfiesI_neg ⟨ih₁ hΓ, ih₂ hΓ⟩)
  | notNotI _ ih => exact satisfiesI_neg_neg.mpr (ih hΓ)
  | notNotE _ ih => exact satisfiesI_neg_neg.mp (ih hΓ)
  | orI1 _ ih => exact satisfiesI_or_iff_cases.mpr (Or.inr (Or.inr (satisfiesI_and.mp (ih hΓ))))
  | orI2 _ ih => exact satisfiesI_or_iff_cases.mpr (Or.inr (Or.inl (satisfiesI_and.mp (ih hΓ))))
  | orI3 _ ih => exact satisfiesI_or_iff_cases.mpr (Or.inl (satisfiesI_and.mp (ih hΓ)))
  | @orE Γ' _ _ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    have lift {H : ModalWeakKleeneFormula P} (hH : H.SatisfiesI R V s) :
        ∀ D ∈ insert H Γ', D.SatisfiesI R V s :=
      fun D hD ↦ (Set.mem_insert_iff.mp hD).elim (fun hEq ↦ hEq ▸ hH) (hΓ D)
    rcases satisfiesI_or_iff_cases.mp (ih₀ hΓ) with h₁ | h₂ | h₃
    · exact ih₁ (lift (satisfiesI_and.mpr h₁))
    · exact ih₂ (lift (satisfiesI_and.mpr h₂))
    · exact ih₃ (lift (satisfiesI_and.mpr h₃))
  | andI _ _ ih₁ ih₂ => exact satisfiesI_and.mpr ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andE1 _ ih => exact (satisfiesI_and.mp (ih hΓ)).1
  | andE2 _ ih => exact (satisfiesI_and.mp (ih hΓ)).2
  | boxI _ ih =>
    exact satisfiesI_box.mpr fun t hst ↦
      ih fun B hB ↦ satisfiesI_box.mp (hΓ B.box (Set.mem_image_of_mem box hB)) t hst
  | notOrI _ ih => exact satisfiesI_neg_or.mpr (satisfiesI_and.mp (ih hΓ))
  | notOrE _ ih => exact satisfiesI_and.mpr (satisfiesI_neg_or.mp (ih hΓ))
  | notAndI _ ih => exact satisfiesI_neg_and.mpr (ih hΓ)
  | notAndE _ ih => exact satisfiesI_neg_and.mp (ih hΓ)
  | notBoxI _ ih => exact satisfiesI_box_or_neg_box_iff.mpr (ih hΓ)
  | notBoxE _ ih => exact satisfiesI_box_or_neg_box_iff.mp (ih hΓ)

/-- Soundness of $\mathsf{S3VML\text{--}I}$: `DerivesI Γ A → EntailsI Γ A`. -/
theorem DerivesI.entailsI {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesI Γ A) : EntailsI Γ A := entailsI_iff.mpr fun _ _ _ _ _ hΓ ↦ h.satisfiesI hΓ

/-- Canonical world carrier for $\mathsf{S3VML\text{--}I}$: the subtype of all `IsMCSI` sets. -/
abbrev CanonicalWorldI (P : Type u) : Type u := {Δ : Set (ModalWeakKleeneFormula P) // IsMCSI Δ}
/-- Canonical accessibility relation on `CanonicalWorldI P`. -/
def canonicalRelI (Δ Θ : CanonicalWorldI P) : Prop :=
  ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1
lemma canonicalRelI_def (Δ Θ : CanonicalWorldI P) :
    canonicalRelI Δ Θ = ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := rfl
@[simp, grind =] theorem canonicalRelI_iff {Δ Θ : CanonicalWorldI P} :
    canonicalRelI Δ Θ ↔ ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := Iff.rfl

private noncomputable def canonicalValAux (Δ : Set (ModalWeakKleeneFormula P)) (p : P) : Kleene3 :=
  @ite _ (var p ∈ Δ ∧ (var p).neg ∉ Δ) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ ∧ (var p).neg ∈ Δ) (Classical.propDecidable _) .falseVal .undef)
private lemma canonicalValAux_eq_trueVal_iff {Δ : Set (ModalWeakKleeneFormula P)} (hΔ : IsMCSI Δ)
    {p : P} : canonicalValAux Δ p = .trueVal ↔ var p ∈ Δ := by
  dsimp [canonicalValAux]; split_ifs with h₁ h₂
  · exact ⟨fun _ ↦ h₁.1, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun hp ↦ absurd hp h₂.1⟩
  · exact ⟨nofun, fun hp ↦ h₁ ⟨hp, fun hnp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩⟩⟩
private lemma canonicalValAux_eq_falseVal_iff {Δ : Set (ModalWeakKleeneFormula P)} (hΔ : IsMCSI Δ)
    {p : P} : canonicalValAux Δ p = .falseVal ↔ (var p).neg ∈ Δ := by
  dsimp [canonicalValAux]; split_ifs with h₁ h₂
  · exact ⟨nofun, fun hnp ↦ False.elim (h₁.2 hnp)⟩
  · exact ⟨fun _ ↦ h₂.2, fun _ ↦ rfl⟩
  · exact ⟨nofun, fun hnp ↦ h₂ ⟨fun hp ↦ hΔ.not_mem_and_neg_mem (var p) ⟨hp, hnp⟩, hnp⟩⟩

/-- Canonical three-valued valuation on `CanonicalWorldI P`, assigning `.trueVal` when
`var p ∈ Δ.1`, `.falseVal` when `(var p).neg ∈ Δ.1`, and `.undef` otherwise. -/
noncomputable def canonicalValI (Δ : CanonicalWorldI P) (p : P) : Kleene3 :=
  @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef)
lemma canonicalValI_def (Δ : CanonicalWorldI P) (p : P) : canonicalValI Δ p =
    @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
      (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef) := rfl
@[simp, grind =] theorem canonicalValI_eq_trueVal_iff {Δ : CanonicalWorldI P} {p : P} :
    canonicalValI Δ p = .trueVal ↔ var p ∈ Δ.1 := canonicalValAux_eq_trueVal_iff Δ.2
@[simp, grind =] theorem canonicalValI_eq_falseVal_iff {Δ : CanonicalWorldI P} {p : P} :
    canonicalValI Δ p = .falseVal ↔ (var p).neg ∈ Δ.1 := canonicalValAux_eq_falseVal_iff Δ.2
@[simp, grind =] theorem canonicalValI_eq_undef_iff {Δ : CanonicalWorldI P} {p : P} :
    canonicalValI Δ p = .undef ↔ var p ∉ Δ.1 ∧ (var p).neg ∉ Δ.1 := by
  rw [← canonicalValI_eq_trueVal_iff, ← canonicalValI_eq_falseVal_iff]
  cases canonicalValI Δ p <;> simp

private theorem evalI_eq_trueVal_iff_and_neg_of_canonical {W : Type u}
    (setOf : W → Set (ModalWeakKleeneFormula P)) (hMCS : ∀ w : W, IsMCSI (setOf w))
    (R : W → W → Prop) (hR_imp : ∀ {w u : W} {B : ModalWeakKleeneFormula P},
      R w u → B.box ∈ setOf w → B ∈ setOf u)
    (hUnbox : ∀ {w : W} {D : ModalWeakKleeneFormula P},
      D.box ∉ setOf w → ∃ u : W, R w u ∧ D ∉ setOf u) (V : W → P → Kleene3)
    (hV_true : ∀ (w : W) (p : P), V w p = .trueVal ↔ var p ∈ setOf w)
    (hV_false : ∀ (w : W) (p : P), V w p = .falseVal ↔ (var p).neg ∈ setOf w)
    (B : ModalWeakKleeneFormula P) (w : W) :
    (B.evalI R V w = .trueVal ↔ B ∈ setOf w) ∧
      (B.neg.evalI R V w = .trueVal ↔ B.neg ∈ setOf w) := by
  induction B generalizing w with
  | var p =>
    exact ⟨by rw [evalI_var, hV_true],
      by rw [evalI_neg, evalI_var, Kleene3.wkNeg_eq_trueVal_iff, hV_false]⟩
  | neg C ih =>
    exact ⟨(ih w).2, by
      rw [evalI_neg, evalI_neg, Kleene3.wkNeg_wkNeg, (ih w).1, (hMCS w).neg_neg_mem_iff]⟩
  | and C D ihC ihD =>
    refine ⟨?_, ?_⟩
    · rw [evalI_and, Kleene3.wkAnd_eq_trueVal_iff, (ihC w).1, (ihD w).1]
      exact ⟨fun ⟨hC, hD⟩ ↦ (hMCS w).mem_of_derivesI (.andI (.hyp hC) (.hyp hD)),
        fun hCD ↦ ⟨(hMCS w).mem_of_derivesI (.andE1 (.hyp hCD)),
          (hMCS w).mem_of_derivesI (.andE2 (.hyp hCD))⟩⟩
    · rw [← satisfiesI_iff, satisfiesI_neg_and, satisfiesI_or_iff_cases]
      simp only [satisfiesI_neg_neg]
      simp only [satisfiesI_iff, (ihC w).1, (ihC w).2, (ihD w).1, (ihD w).2]
      have hdm : (C.and D).neg ∈ setOf w ↔ C.neg.or D.neg ∈ setOf w :=
        ⟨fun h ↦ (hMCS w).mem_of_derivesI (.notAndE (.hyp h)),
          fun h ↦ (hMCS w).mem_of_derivesI (.notAndI (.hyp h))⟩
      rw [hdm, (hMCS w).mem_or_iff, (hMCS w).neg_neg_mem_iff, (hMCS w).neg_neg_mem_iff]
  | or C D ihC ihD =>
    refine ⟨by rw [← satisfiesI_iff, satisfiesI_or_iff_cases]; simp only [satisfiesI_iff,
      (ihC w).1, (ihC w).2, (ihD w).1, (ihD w).2, (hMCS w).mem_or_iff], ?_⟩
    rw [← satisfiesI_iff, satisfiesI_neg_or, satisfiesI_iff, satisfiesI_iff, (ihC w).2, (ihD w).2]
    exact ⟨fun ⟨hCn, hDn⟩ ↦ (hMCS w).mem_of_derivesI (.notOrI (.andI (.hyp hCn) (.hyp hDn))),
      fun h ↦ ⟨(hMCS w).mem_of_derivesI (.andE1 (.notOrE (.hyp h))),
        (hMCS w).mem_of_derivesI (.andE2 (.notOrE (.hyp h)))⟩⟩
  | box C ih =>
    refine ⟨?_, ?_⟩
    · rw [evalI_box_eq_trueVal_iff]
      refine ⟨fun hall ↦ ?_, fun hbox u hR ↦ (ih u).1.mpr (hR_imp hR hbox)⟩
      by_contra hnot; rcases hUnbox hnot with ⟨u, hR, hCnot⟩; exact hCnot ((ih u).1.mp (hall u hR))
    · rw [← satisfiesI_iff, satisfiesI_neg_box_iff_or]
      simp only [satisfiesI_iff, fun u ↦ (ih u).1, fun u ↦ (ih u).2]
      refine ⟨fun ⟨hall, u₁, hR₁, hCn₁⟩ ↦ ?_, fun hneg ↦ ?_⟩
      · have hbox_em : (C.or C.neg).box ∈ setOf w := by
          by_contra hnot; rcases hUnbox hnot with ⟨u, hR, hnot_or⟩
          exact hnot_or ((hMCS u).mem_or_neg_mem_iff.mpr (hall u hR))
        rcases (hMCS w).mem_or_neg_mem_iff.mp
          ((hMCS w).mem_of_derivesI (.notBoxI (.hyp hbox_em))) with hbox | hneg
        · exact False.elim ((hMCS u₁).not_mem_and_neg_mem C ⟨hR_imp hR₁ hbox, hCn₁⟩)
        · exact hneg
      · have hbox_em : (C.or C.neg).box ∈ setOf w :=
          (hMCS w).mem_of_derivesI (.notBoxE (.hyp ((hMCS w).mem_or_neg_mem_iff.mpr (Or.inr hneg))))
        have hall : ∀ u : W, R w u → C ∈ setOf u ∨ C.neg ∈ setOf u :=
          fun u hR ↦ (hMCS u).mem_or_neg_mem_iff.mp (hR_imp hR hbox_em)
        rcases hUnbox (fun hbox ↦ (hMCS w).not_mem_and_neg_mem C.box ⟨hbox, hneg⟩) with
          ⟨u, hR, hCnot⟩
        exact ⟨hall, u, hR, (hall u hR).resolve_left hCnot⟩

private lemma exists_canonicalRelI_not_mem_of_box_not_mem {Δ : CanonicalWorldI P}
    {D : ModalWeakKleeneFormula P} (h : D.box ∉ Δ.1) :
    ∃ Θ : CanonicalWorldI P, canonicalRelI Δ Θ ∧ D ∉ Θ.1 := by
  have hnot : ¬ DerivesI {C | C.box ∈ Δ.1} D := fun hd ↦ h <|
    Δ.2.mem_of_derivesI ((DerivesI.boxI hd).mono (by rintro _ ⟨C, hC, rfl⟩; exact hC))
  rcases exists_isMCSI_superset_not_mem hnot with ⟨Θ₀, hsub, hΘ₀, hDnot⟩
  exact ⟨⟨Θ₀, hΘ₀⟩, fun B hB ↦ hsub hB, hDnot⟩

/-- Simultaneous canonical Truth Lemma for $\mathsf{S3VML\text{--}I}$. -/
theorem evalI_canonicalValI_eq_trueVal_iff_and_neg (B : ModalWeakKleeneFormula P)
    (Δ : CanonicalWorldI P) :
    (B.evalI canonicalRelI canonicalValI Δ = .trueVal ↔ B ∈ Δ.1) ∧
      (B.neg.evalI canonicalRelI canonicalValI Δ = .trueVal ↔ B.neg ∈ Δ.1) :=
  evalI_eq_trueVal_iff_and_neg_of_canonical Subtype.val Subtype.prop canonicalRelI
    (fun hR hB ↦ hR _ hB) exists_canonicalRelI_not_mem_of_box_not_mem canonicalValI
    (fun _ _ ↦ canonicalValI_eq_trueVal_iff) (fun _ _ ↦ canonicalValI_eq_falseVal_iff) B Δ

section CompletenessI
variable {Γ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
  {Δ : CanonicalWorldI P}
theorem evalI_canonicalValI_eq_trueVal_iff :
    B.evalI canonicalRelI canonicalValI Δ = .trueVal ↔ B ∈ Δ.1 :=
  (evalI_canonicalValI_eq_trueVal_iff_and_neg B Δ).1
/-- Canonical Truth Lemma (`SatisfiesI` form) for $\mathsf{S3VML\text{--}I}$. -/
theorem satisfiesI_canonicalValI_iff : B.SatisfiesI canonicalRelI canonicalValI Δ ↔ B ∈ Δ.1 :=
  satisfiesI_iff.trans evalI_canonicalValI_eq_trueVal_iff
theorem evalI_canonicalValI_eq_falseVal_iff :
    B.evalI canonicalRelI canonicalValI Δ = .falseVal ↔ B.neg ∈ Δ.1 := by
  rw [← Kleene3.wkNeg_eq_trueVal_iff, ← evalI_neg]
  exact (evalI_canonicalValI_eq_trueVal_iff_and_neg B Δ).2
theorem evalI_canonicalValI_eq_undef_iff :
    B.evalI canonicalRelI canonicalValI Δ = .undef ↔ B ∉ Δ.1 ∧ B.neg ∉ Δ.1 := by
  rw [← evalI_canonicalValI_eq_trueVal_iff, ← evalI_canonicalValI_eq_falseVal_iff]
  cases B.evalI canonicalRelI canonicalValI Δ <;> simp
/-- Strong completeness of $\mathsf{S3VML\text{--}I}$: `EntailsI Γ A → DerivesI Γ A`. -/
theorem derivesI_of_entailsI (h : EntailsI Γ A) : DerivesI Γ A := by
  by_contra hnot
  rcases exists_isMCSI_superset_not_mem hnot with ⟨Λ, hΓΛ, hΛ, hAnot⟩
  exact hAnot <| satisfiesI_canonicalValI_iff.mp <|
    h.satisfiesI (s := (⟨Λ, hΛ⟩ : CanonicalWorldI P)) fun _ hC ↦
      satisfiesI_canonicalValI_iff.mpr (hΓΛ hC)
/-- Soundness and strong completeness of $\mathsf{S3VML\text{--}I}$ (`DerivesI ↔ EntailsI`). -/
theorem derivesI_iff_entailsI : DerivesI Γ A ↔ EntailsI Γ A :=
  ⟨DerivesI.entailsI, derivesI_of_entailsI⟩
/-- Semantic entailment compactness under Semantics I. -/
theorem entailsI_iff_exists_finset : EntailsI Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
    (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ EntailsI (↑Γ₀) A := by
  simp_rw [← derivesI_iff_entailsI]; exact derivesI_iff_exists_finset
end CompletenessI

/-- No modal formula is derivable from `∅` in $\mathsf{S3VML\text{--}I}$. -/
theorem not_derivesI_empty (A : ModalWeakKleeneFormula P) : ¬ DerivesI ∅ A :=
  fun h ↦ not_entailsI_empty A h.entailsI
/-- Over a nonempty variable carrier `P`, `∅` is syntactically consistent in `DerivesI`. -/
theorem isConsistentI_empty [Nonempty P] : IsConsistentI (∅ : Set (ModalWeakKleeneFormula P)) :=
  let ⟨p₀⟩ := ‹Nonempty P›
  isConsistentI_iff_exists_not_derivesI.mpr ⟨var p₀, not_derivesI_empty (var p₀)⟩
/-- Over a nonempty variable carrier `P`, `∅` is a maximal consistent set in `DerivesI`. -/
theorem isMCSI_empty [Nonempty P] : IsMCSI (∅ : Set (ModalWeakKleeneFormula P)) :=
  ⟨isConsistentI_empty, fun A hA ↦ False.elim (not_derivesI_empty A hA), by simp⟩

/-! ### Modal Derivations and Separation Witnesses in Case I -/

/-- In $\mathsf{S3VML\text{--}I}$, a boxed contradiction `□(p ∧ ¬p)` derives `□q` for any atom `q`
without requiring local definedness of `q` at the current world. -/
theorem derivesI_box_of_box_contradiction (p q : P) :
    DerivesI {((var p).and (var p).neg).box} (var q).box := by
  have hq : DerivesI {(var p).and (var p).neg} (var q) :=
    .efq (.andE1 (.hyp rfl)) (.andE2 (.hyp rfl))
  simpa using DerivesI.boxI hq

/-- Local definedness `p ∨ ¬p` does not derive modal definedness `□(p ∨ ¬p)` in `DerivesI`,
separating Case I from Case II's persistence rule. -/
theorem not_derivesI_box_or_neg_of_or_neg (p : P) :
    ¬ DerivesI {(var p).or (var p).neg} (((var p).or (var p).neg).box) := by
  intro hd
  let R : Bool → Bool → Prop := fun b₁ b₂ ↦ b₁ = false ∧ b₂ = true
  let V : Bool → P → Kleene3 := fun b _ ↦ bif b then .undef else .trueVal
  have hs : ((var p).or (var p).neg).SatisfiesI R V false :=
    satisfiesI_or_neg_self_iff.mpr (by simp [V])
  have hbox : (((var p).or (var p).neg).box).SatisfiesI R V false :=
    hd.satisfiesI fun B hB ↦ hB.symm ▸ hs
  exact satisfiesI_or_neg_self_iff.mp (satisfiesI_box.mp hbox true ⟨rfl, rfl⟩) (by simp [V])

/-- Reflexivity elimination `□p ⊢ p` is unprovable in `DerivesI`, separating `DerivesI` from
`DerivesIS4`. -/
theorem not_derivesI_self_of_box (p : P) : ¬ DerivesI {(var p).box} (var p) := by
  intro hd
  let R : Unit → Unit → Prop := fun _ _ ↦ False
  let V : Unit → P → Kleene3 := fun _ _ ↦ .undef
  have hbox : ((var p).box).SatisfiesI R V () := satisfiesI_box.mpr fun _ hR ↦ False.elim hR
  have hp : (var p).SatisfiesI R V () := hd.satisfiesI fun B hB ↦ hB.symm ▸ hbox
  rw [satisfiesI_var] at hp; exact absurd hp nofun

/-! ### Three-Valued $\mathsf{S4}$ Modal Logic for Case I (`DerivesIS4`) -/

/-- Natural deduction proof system for Case I three-valued $\mathsf{S4}$ modal Weak Kleene logic,
replacing `boxI` with boxed-context necessitation `boxIS4` and adding `boxE`. -/
inductive DerivesIS4 : Set (ModalWeakKleeneFormula P) → ModalWeakKleeneFormula P → Prop where
  /-- Assumption rule: any formula `A ∈ Γ` is derivable from `Γ`. -/
  | hyp {Γ A} (h : A ∈ Γ) : DerivesIS4 Γ A
  /-- Simultaneous assumption-grafting (structural cut). -/
  | subst {Γ Δ B} (hΔ : DerivesIS4 Δ B) (hΓ : ∀ C ∈ Δ, DerivesIS4 Γ C) : DerivesIS4 Γ B
  /-- Explosion (`EFQ`): from `A` and `¬A`, derive any formula `B`. -/
  | efq {Γ A B} (h : DerivesIS4 Γ A) (hn : DerivesIS4 Γ A.neg) : DerivesIS4 Γ B
  /-- Double-negation introduction (`¬¬I`): from `A`, derive `¬¬A`. -/
  | notNotI {Γ A} (h : DerivesIS4 Γ A) : DerivesIS4 Γ A.neg.neg
  /-- Double-negation elimination (`¬¬E`): from `¬¬A`, derive `A`. -/
  | notNotE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ A.neg.neg) : DerivesIS4 Γ A
  /-- First guarded disjunction introduction (`∨I₁`): from `¬A ∧ B`, derive `A ∨ B`. -/
  | orI1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.neg.and B)) :
      DerivesIS4 Γ (A.or B)
  /-- Second guarded disjunction introduction (`∨I₂`): from `A ∧ ¬B`, derive `A ∨ B`. -/
  | orI2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.and B.neg)) :
      DerivesIS4 Γ (A.or B)
  /-- Third guarded disjunction introduction (`∨I₃`): from `A ∧ B`, derive `A ∨ B`. -/
  | orI3 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.and B)) : DerivesIS4 Γ (A.or B)
  /-- Three-branch disjunction elimination (`∨E`) discharging `A ∧ B`, `A ∧ ¬B`, and `¬A ∧ B`. -/
  | orE {Γ} {A B C : ModalWeakKleeneFormula P} (hor : DerivesIS4 Γ (A.or B))
      (h₁ : DerivesIS4 (insert (A.and B) Γ) C) (h₂ : DerivesIS4 (insert (A.and B.neg) Γ) C)
      (h₃ : DerivesIS4 (insert (A.neg.and B) Γ) C) : DerivesIS4 Γ C
  /-- Conjunction introduction (`∧I`): from `A` and `B`, derive `A ∧ B`. -/
  | andI {Γ A B} (hA : DerivesIS4 Γ A) (hB : DerivesIS4 Γ B) : DerivesIS4 Γ (A.and B)
  /-- Left conjunction elimination (`∧E₁`): from `A ∧ B`, derive `A`. -/
  | andE1 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.and B)) : DerivesIS4 Γ A
  /-- Right conjunction elimination (`∧E₂`): from `A ∧ B`, derive `B`. -/
  | andE2 {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.and B)) : DerivesIS4 Γ B
  /-- $\mathsf{S4}$ modal necessitation (`□I'`): from `(box '' Γ) ⊢ A`, derive `(box '' Γ) ⊢ □A`. -/
  | boxIS4 {Γ A} (h : DerivesIS4 (box '' Γ) A) : DerivesIS4 (box '' Γ) A.box
  /-- Modal reflexivity elimination (`□E`): from `□A`, derive `A`. -/
  | boxE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ A.box) : DerivesIS4 Γ A
  /-- Negated disjunction introduction (`¬∨I`): from `¬A ∧ ¬B`, derive `¬(A ∨ B)`. -/
  | notOrI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.neg.and B.neg)) :
      DerivesIS4 Γ (A.or B).neg
  /-- Negated disjunction elimination (`¬∨E`): from `¬(A ∨ B)`, derive `¬A ∧ ¬B`. -/
  | notOrE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.or B).neg) :
      DerivesIS4 Γ (A.neg.and B.neg)
  /-- Negated conjunction introduction (`¬∧I`): from `¬A ∨ ¬B`, derive `¬(A ∧ B)`. -/
  | notAndI {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.neg.or B.neg)) :
      DerivesIS4 Γ (A.and B).neg
  /-- Negated conjunction elimination (`¬∧E`): from `¬(A ∧ B)`, derive `¬A ∨ ¬B`. -/
  | notAndE {Γ} {A B : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.and B).neg) :
      DerivesIS4 Γ (A.neg.or B.neg)
  /-- Modal definedness introduction (`¬□I`): from `□(A ∨ ¬A)`, derive `□A ∨ ¬□A`. -/
  | notBoxI {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.or A.neg).box) :
      DerivesIS4 Γ (A.box.or A.box.neg)
  /-- Modal definedness elimination (`¬□E`): from `□A ∨ ¬□A`, derive `□(A ∨ ¬A)`. -/
  | notBoxE {Γ} {A : ModalWeakKleeneFormula P} (h : DerivesIS4 Γ (A.box.or A.box.neg)) :
      DerivesIS4 Γ (A.or A.neg).box

section DerivesIS4Meta
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
theorem DerivesIS4.mono (hsub : Γ ⊆ Δ) (h : DerivesIS4 Γ A) : DerivesIS4 Δ A :=
  .subst h fun _ hC ↦ .hyp (hsub hC)
theorem DerivesIS4.cut_insert (hA : DerivesIS4 Γ A) (hB : DerivesIS4 (insert A Γ) B) :
    DerivesIS4 Γ B :=
  .subst hB fun _ hC ↦ (Set.mem_insert_iff.mp hC).elim (fun hEq ↦ hEq ▸ hA) .hyp
theorem derivesIS4_setOf_derivesIS4_iff : DerivesIS4 {C | DerivesIS4 Γ C} A ↔ DerivesIS4 Γ A :=
  ⟨fun h ↦ .subst h fun _ hC ↦ hC, fun h ↦ .hyp h⟩

/-- Every $\mathsf{S3VML\text{--}I}$ derivation embeds into `DerivesIS4`. -/
theorem DerivesI.derivesIS4 (h : DerivesI Γ A) : DerivesIS4 Γ A := by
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
  | boxI _ ih =>
    exact .boxIS4 (.subst ih fun C hC ↦ .boxE (.hyp (Set.mem_image_of_mem box hC)))
  | notOrI _ ih => exact .notOrI ih
  | notOrE _ ih => exact .notOrE ih
  | notAndI _ ih => exact .notAndI ih
  | notAndE _ ih => exact .notAndE ih
  | notBoxI _ ih => exact .notBoxI ih
  | notBoxE _ ih => exact .notBoxE ih

/-- Syntactic compactness of `DerivesIS4`. -/
theorem derivesIS4_iff_exists_finset : DerivesIS4 Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
    (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ DerivesIS4 (↑Γ₀) A := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  induction h with
  | @hyp _ C hC => exact ⟨{C}, by simpa using hC, .hyp (by simp)⟩
  | subst _ _ ihΔ ihΓ => exact finset_of_subst DerivesIS4 .subst DerivesIS4.mono ihΔ ihΓ
  | efq _ _ ih₁ ih₂ => exact finset_of_binary DerivesIS4 DerivesIS4.mono .efq ih₁ ih₂
  | notNotI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotI d₀⟩
  | notNotE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notNotE d₀⟩
  | orI1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI1 d₀⟩
  | orI2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI2 d₀⟩
  | orI3 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .orI3 d₀⟩
  | orE _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    exact finset_of_orE DerivesIS4 .orE DerivesIS4.mono ih₀ ih₁ ih₂ ih₃
  | andI _ _ ih₁ ih₂ => exact finset_of_binary DerivesIS4 DerivesIS4.mono .andI ih₁ ih₂
  | andE1 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE1 d₀⟩
  | andE2 _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .andE2 d₀⟩
  | @boxIS4 Γ' _ _ ih =>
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
      by rw [Finset.coe_image]; exact .boxIS4 (dT₀.mono hT₀_sub)⟩
  | boxE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .boxE d₀⟩
  | notOrI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrI d₀⟩
  | notOrE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notOrE d₀⟩
  | notAndI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndI d₀⟩
  | notAndE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notAndE d₀⟩
  | notBoxI _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxI d₀⟩
  | notBoxE _ ih => rcases ih with ⟨Γ₀, h₀, d₀⟩; exact ⟨Γ₀, h₀, .notBoxE d₀⟩
end DerivesIS4Meta

/-- Every propositional Weak Kleene derivation lifts along `ofPropositional` into `DerivesIS4`. -/
theorem DerivesIS4.of_weakKleene {Γ : Set (WeakKleeneFormula P)} {A : WeakKleeneFormula P}
    (h : WeakKleeneFormula.Derives Γ A) :
    DerivesIS4 (ofPropositional '' Γ) (ofPropositional A) := (DerivesI.of_weakKleene h).derivesIS4
/-- Positive introspection (`□A ⊢ □□A`) in `DerivesIS4`, derived via `boxIS4` on `{A}`. -/
theorem DerivesIS4.box_box (A : ModalWeakKleeneFormula P) : DerivesIS4 {A.box} A.box.box := by
  simpa using DerivesIS4.boxIS4 (Γ := {A}) (.hyp (Set.mem_image_of_mem box rfl))

/-- Syntactic inconsistency in Case I $\mathsf{S4}$ (`DerivesIS4`). -/
def IsInconsistentIS4 (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ∀ A, DerivesIS4 Γ A
lemma isInconsistentIS4_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsInconsistentIS4 Γ = ∀ A, DerivesIS4 Γ A := rfl
/-- Syntactic consistency in Case I $\mathsf{S4}$ (`DerivesIS4`). -/
def IsConsistentIS4 (Γ : Set (ModalWeakKleeneFormula P)) : Prop := ¬ IsInconsistentIS4 Γ
lemma isConsistentIS4_def (Γ : Set (ModalWeakKleeneFormula P)) :
    IsConsistentIS4 Γ = ¬ IsInconsistentIS4 Γ := rfl
/-- Maximal consistent set (`IsMCSIS4`) for Case I $\mathsf{S4}$ (`DerivesIS4`). -/
def IsMCSIS4 (Δ : Set (ModalWeakKleeneFormula P)) : Prop :=
  IsConsistentIS4 Δ ∧ (∀ A, DerivesIS4 Δ A → A ∈ Δ) ∧
    ∀ A B : ModalWeakKleeneFormula P,
      A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ
lemma isMCSIS4_def (Δ : Set (ModalWeakKleeneFormula P)) :
    IsMCSIS4 Δ = (IsConsistentIS4 Δ ∧ (∀ A, DerivesIS4 Δ A → A ∈ Δ) ∧
      ∀ A B : ModalWeakKleeneFormula P,
        A.or B ∈ Δ → A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ) := rfl

section ConsistencyIS4Lemmas
variable {Γ Δ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
@[simp, grind =] theorem isInconsistentIS4_iff : IsInconsistentIS4 Γ ↔ ∀ C, DerivesIS4 Γ C :=
  Iff.rfl
@[simp, grind =] theorem isConsistentIS4_iff : IsConsistentIS4 Γ ↔ ¬ IsInconsistentIS4 Γ := Iff.rfl
theorem isConsistentIS4_iff_exists_not_derivesIS4 : IsConsistentIS4 Γ ↔ ∃ C, ¬ DerivesIS4 Γ C := by
  rw [isConsistentIS4_iff, isInconsistentIS4_iff]; push Not; rfl
@[grind =] theorem isMCSIS4_iff : IsMCSIS4 Δ ↔ IsConsistentIS4 Δ ∧ (∀ C, DerivesIS4 Δ C → C ∈ Δ) ∧
    ∀ C D : ModalWeakKleeneFormula P,
      C.or D ∈ Δ → C.and D ∈ Δ ∨ C.and D.neg ∈ Δ ∨ C.neg.and D ∈ Δ := Iff.rfl
theorem IsMCSIS4.isConsistentIS4 (hΔ : IsMCSIS4 Δ) : IsConsistentIS4 Δ := hΔ.1
theorem IsMCSIS4.mem_of_derivesIS4 (hΔ : IsMCSIS4 Δ) (h : DerivesIS4 Δ A) : A ∈ Δ := hΔ.2.1 A h
theorem IsMCSIS4.or_mem_cases (hΔ : IsMCSIS4 Δ) (h : A.or B ∈ Δ) :
    A.and B ∈ Δ ∨ A.and B.neg ∈ Δ ∨ A.neg.and B ∈ Δ := hΔ.2.2 A B h
/-- Every `IsMCSIS4` set for `DerivesIS4` is also an `IsMCSI` set for `DerivesI`. -/
theorem IsMCSIS4.isMCSI (hΔ : IsMCSIS4 Δ) : IsMCSI Δ :=
  ⟨fun hinc ↦ isConsistentIS4_iff.mp hΔ.isConsistentIS4
      (isInconsistentIS4_iff.mpr fun C ↦ (isInconsistentI_iff.mp hinc C).derivesIS4),
    fun _ hC ↦ hΔ.mem_of_derivesIS4 hC.derivesIS4, fun _ _ hor ↦ hΔ.or_mem_cases hor⟩
theorem IsMCSIS4.not_mem_and_neg_mem (hΔ : IsMCSIS4 Δ) (C : ModalWeakKleeneFormula P) :
    ¬ (C ∈ Δ ∧ C.neg ∈ Δ) := hΔ.isMCSI.not_mem_and_neg_mem C
theorem IsMCSIS4.mem_or_neg_mem_iff (hΔ : IsMCSIS4 Δ) : A.or A.neg ∈ Δ ↔ A ∈ Δ ∨ A.neg ∈ Δ :=
  hΔ.isMCSI.mem_or_neg_mem_iff
/-- General Zorn–Lindenbaum extension lemma for `DerivesIS4` over an arbitrary `P : Type u`. -/
theorem exists_isMCSIS4_superset (h : ¬ DerivesIS4 Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSIS4 Λ ∧ ¬ DerivesIS4 Λ A := by
  rcases zorn_lindenbaum DerivesIS4 .hyp DerivesIS4.mono DerivesIS4.cut_insert .orE
    derivesIS4_iff_exists_finset.mp h with ⟨Λ, hΓΛ, hnotΛ, hcl, hor⟩
  exact ⟨Λ, hΓΛ, ⟨isConsistentIS4_iff_exists_not_derivesIS4.mpr ⟨A, hnotΛ⟩, hcl, hor⟩, hnotΛ⟩
/-- Whenever `¬ DerivesIS4 Γ A`, `Γ` extends to an `IsMCSIS4` set `Λ ⊇ Γ` omitting `A`. -/
theorem exists_isMCSIS4_superset_not_mem (h : ¬ DerivesIS4 Γ A) :
    ∃ Λ : Set (ModalWeakKleeneFormula P), Γ ⊆ Λ ∧ IsMCSIS4 Λ ∧ A ∉ Λ :=
  let ⟨Λ, hΓΛ, hΛ, hnotΛ⟩ := exists_isMCSIS4_superset h; ⟨Λ, hΓΛ, hΛ, fun hA ↦ hnotΛ (.hyp hA)⟩
end ConsistencyIS4Lemmas

/-- Pointed-model soundness of `DerivesIS4` over any reflexive and transitive ($\mathsf{S4}$)
three-valued Kripke model `(S, R, V)`. -/
theorem DerivesIS4.satisfiesI {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesIS4 Γ A) {S : Type w} {R : S → S → Prop} {V : S → P → Kleene3}
    (hr : Std.Refl R) (htr : IsTrans S R) {s : S}
    (hΓ : ∀ B ∈ Γ, B.SatisfiesI R V s) : A.SatisfiesI R V s := by
  induction h generalizing s with
  | hyp hA => exact hΓ _ hA
  | subst _ _ ihΔ ihΓ => exact ihΔ fun C hC ↦ ihΓ C hC hΓ
  | efq _ _ ih₁ ih₂ => exact False.elim (not_satisfiesI_and_satisfiesI_neg ⟨ih₁ hΓ, ih₂ hΓ⟩)
  | notNotI _ ih => exact satisfiesI_neg_neg.mpr (ih hΓ)
  | notNotE _ ih => exact satisfiesI_neg_neg.mp (ih hΓ)
  | orI1 _ ih => exact satisfiesI_or_iff_cases.mpr (Or.inr (Or.inr (satisfiesI_and.mp (ih hΓ))))
  | orI2 _ ih => exact satisfiesI_or_iff_cases.mpr (Or.inr (Or.inl (satisfiesI_and.mp (ih hΓ))))
  | orI3 _ ih => exact satisfiesI_or_iff_cases.mpr (Or.inl (satisfiesI_and.mp (ih hΓ)))
  | @orE Γ' _ _ _ _ _ _ _ ih₀ ih₁ ih₂ ih₃ =>
    have lift {H : ModalWeakKleeneFormula P} (hH : H.SatisfiesI R V s) :
        ∀ D ∈ insert H Γ', D.SatisfiesI R V s :=
      fun D hD ↦ (Set.mem_insert_iff.mp hD).elim (fun hEq ↦ hEq ▸ hH) (hΓ D)
    rcases satisfiesI_or_iff_cases.mp (ih₀ hΓ) with h₁ | h₂ | h₃
    · exact ih₁ (lift (satisfiesI_and.mpr h₁))
    · exact ih₂ (lift (satisfiesI_and.mpr h₂))
    · exact ih₃ (lift (satisfiesI_and.mpr h₃))
  | andI _ _ ih₁ ih₂ => exact satisfiesI_and.mpr ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andE1 _ ih => exact (satisfiesI_and.mp (ih hΓ)).1
  | andE2 _ ih => exact (satisfiesI_and.mp (ih hΓ)).2
  | boxIS4 _ ih =>
    refine satisfiesI_box.mpr fun t hst ↦ ih ?_
    rintro _ ⟨B, hB, rfl⟩
    exact satisfiesI_box_of_trans htr hst (hΓ B.box (Set.mem_image_of_mem box hB))
  | boxE _ ih => exact satisfiesI_of_box_of_refl hr (ih hΓ)
  | notOrI _ ih => exact satisfiesI_neg_or.mpr (satisfiesI_and.mp (ih hΓ))
  | notOrE _ ih => exact satisfiesI_and.mpr (satisfiesI_neg_or.mp (ih hΓ))
  | notAndI _ ih => exact satisfiesI_neg_and.mpr (ih hΓ)
  | notAndE _ ih => exact satisfiesI_neg_and.mp (ih hΓ)
  | notBoxI _ ih => exact satisfiesI_box_or_neg_box_iff.mpr (ih hΓ)
  | notBoxE _ ih => exact satisfiesI_box_or_neg_box_iff.mp (ih hΓ)

/-- Soundness of `DerivesIS4`: `DerivesIS4 Γ A → EntailsIS4 Γ A`. -/
theorem DerivesIS4.entailsIS4 {Γ : Set (ModalWeakKleeneFormula P)} {A : ModalWeakKleeneFormula P}
    (h : DerivesIS4 Γ A) : EntailsIS4 Γ A :=
  entailsIS4_iff.mpr fun _ _ _ _ hr htr _ hΓ ↦ h.satisfiesI hr htr hΓ

/-- Canonical world carrier for Case I $\mathsf{S4}$: the subtype of all `IsMCSIS4` sets. -/
abbrev CanonicalWorldIS4 (P : Type u) : Type u := {Δ : Set (ModalWeakKleeneFormula P) // IsMCSIS4 Δ}
/-- Canonical accessibility relation on `CanonicalWorldIS4 P`. -/
def canonicalRelIS4 (Δ Θ : CanonicalWorldIS4 P) : Prop :=
  ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1
lemma canonicalRelIS4_def (Δ Θ : CanonicalWorldIS4 P) :
    canonicalRelIS4 Δ Θ = ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := rfl
@[simp, grind =] theorem canonicalRelIS4_iff {Δ Θ : CanonicalWorldIS4 P} :
    canonicalRelIS4 Δ Θ ↔ ∀ B : ModalWeakKleeneFormula P, B.box ∈ Δ.1 → B ∈ Θ.1 := Iff.rfl
/-- Reflexivity of `canonicalRelIS4` on `CanonicalWorldIS4 P`, witnessed by rule `boxE`. -/
theorem refl_canonicalRelIS4 : Std.Refl (canonicalRelIS4 (P := P)) :=
  ⟨fun Δ _ hB ↦ Δ.2.mem_of_derivesIS4 (.boxE (.hyp hB))⟩
/-- Transitivity of `canonicalRelIS4`, witnessed by `DerivesIS4.box_box`. -/
theorem trans_canonicalRelIS4 : IsTrans (CanonicalWorldIS4 P) canonicalRelIS4 :=
  ⟨fun Δ _ _ h₁ h₂ B hB ↦ h₂ B <| h₁ B.box
    (Δ.2.mem_of_derivesIS4 ((DerivesIS4.box_box B).mono (Set.singleton_subset_iff.mpr hB)))⟩
/-- Canonical three-valued valuation on `CanonicalWorldIS4 P`. -/
noncomputable def canonicalValIS4 (Δ : CanonicalWorldIS4 P) (p : P) : Kleene3 :=
  @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
    (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef)
lemma canonicalValIS4_def (Δ : CanonicalWorldIS4 P) (p : P) : canonicalValIS4 Δ p =
    @ite _ (var p ∈ Δ.1 ∧ (var p).neg ∉ Δ.1) (Classical.propDecidable _) .trueVal
      (@ite _ (var p ∉ Δ.1 ∧ (var p).neg ∈ Δ.1) (Classical.propDecidable _) .falseVal .undef) := rfl
@[simp, grind =] theorem canonicalValIS4_eq_trueVal_iff {Δ : CanonicalWorldIS4 P} {p : P} :
    canonicalValIS4 Δ p = .trueVal ↔ var p ∈ Δ.1 := canonicalValAux_eq_trueVal_iff Δ.2.isMCSI
@[simp, grind =] theorem canonicalValIS4_eq_falseVal_iff {Δ : CanonicalWorldIS4 P} {p : P} :
    canonicalValIS4 Δ p = .falseVal ↔ (var p).neg ∈ Δ.1 :=
  canonicalValAux_eq_falseVal_iff Δ.2.isMCSI
@[simp, grind =] theorem canonicalValIS4_eq_undef_iff {Δ : CanonicalWorldIS4 P} {p : P} :
    canonicalValIS4 Δ p = .undef ↔ var p ∉ Δ.1 ∧ (var p).neg ∉ Δ.1 := by
  rw [← canonicalValIS4_eq_trueVal_iff, ← canonicalValIS4_eq_falseVal_iff]
  cases canonicalValIS4 Δ p <;> simp
private lemma exists_canonicalRelIS4_not_mem_of_box_not_mem {Δ : CanonicalWorldIS4 P}
    {D : ModalWeakKleeneFormula P} (h : D.box ∉ Δ.1) :
    ∃ Θ : CanonicalWorldIS4 P, canonicalRelIS4 Δ Θ ∧ D ∉ Θ.1 := by
  have hnot : ¬ DerivesIS4 (box '' {C : ModalWeakKleeneFormula P | C.box ∈ Δ.1}) D := fun hd ↦ h <|
    Δ.2.mem_of_derivesIS4 ((DerivesIS4.boxIS4 hd).mono (by rintro _ ⟨C, hC, rfl⟩; exact hC))
  rcases exists_isMCSIS4_superset_not_mem hnot with ⟨Θ₀, hsub, hΘ₀, hDnot⟩
  exact ⟨⟨Θ₀, hΘ₀⟩, fun B hB ↦ hΘ₀.mem_of_derivesIS4
    (.boxE (.hyp (hsub (Set.mem_image_of_mem _ hB)))), hDnot⟩

/-- Simultaneous canonical Truth Lemma for Case I $\mathsf{S4}$ (`DerivesIS4`). -/
theorem evalI_canonicalValIS4_eq_trueVal_iff_and_neg (B : ModalWeakKleeneFormula P)
    (Δ : CanonicalWorldIS4 P) :
    (B.evalI canonicalRelIS4 canonicalValIS4 Δ = .trueVal ↔ B ∈ Δ.1) ∧
      (B.neg.evalI canonicalRelIS4 canonicalValIS4 Δ = .trueVal ↔ B.neg ∈ Δ.1) :=
  evalI_eq_trueVal_iff_and_neg_of_canonical Subtype.val (fun Θ ↦ Θ.2.isMCSI) canonicalRelIS4
    (fun hR hB ↦ hR _ hB) exists_canonicalRelIS4_not_mem_of_box_not_mem canonicalValIS4
    (fun _ _ ↦ canonicalValIS4_eq_trueVal_iff) (fun _ _ ↦ canonicalValIS4_eq_falseVal_iff) B Δ

section CompletenessIS4
variable {Γ : Set (ModalWeakKleeneFormula P)} {A B : ModalWeakKleeneFormula P}
  {Δ : CanonicalWorldIS4 P}
theorem evalI_canonicalValIS4_eq_trueVal_iff :
    B.evalI canonicalRelIS4 canonicalValIS4 Δ = .trueVal ↔ B ∈ Δ.1 :=
  (evalI_canonicalValIS4_eq_trueVal_iff_and_neg B Δ).1
/-- Canonical Truth Lemma (`SatisfiesI` form) for Case I $\mathsf{S4}$. -/
theorem satisfiesI_canonicalValIS4_iff : B.SatisfiesI canonicalRelIS4 canonicalValIS4 Δ ↔ B ∈ Δ.1 :=
  satisfiesI_iff.trans evalI_canonicalValIS4_eq_trueVal_iff
theorem evalI_canonicalValIS4_eq_falseVal_iff :
    B.evalI canonicalRelIS4 canonicalValIS4 Δ = .falseVal ↔ B.neg ∈ Δ.1 := by
  rw [← Kleene3.wkNeg_eq_trueVal_iff, ← evalI_neg]
  exact (evalI_canonicalValIS4_eq_trueVal_iff_and_neg B Δ).2
theorem evalI_canonicalValIS4_eq_undef_iff :
    B.evalI canonicalRelIS4 canonicalValIS4 Δ = .undef ↔ B ∉ Δ.1 ∧ B.neg ∉ Δ.1 := by
  rw [← evalI_canonicalValIS4_eq_trueVal_iff, ← evalI_canonicalValIS4_eq_falseVal_iff]
  cases B.evalI canonicalRelIS4 canonicalValIS4 Δ <;> simp
/-- Strong completeness of `DerivesIS4`: `EntailsIS4 Γ A → DerivesIS4 Γ A`. -/
theorem derivesIS4_of_entailsIS4 (h : EntailsIS4 Γ A) : DerivesIS4 Γ A := by
  by_contra hnot
  rcases exists_isMCSIS4_superset_not_mem hnot with ⟨Λ, hΓΛ, hΛ, hAnot⟩
  exact hAnot <| satisfiesI_canonicalValIS4_iff.mp <|
    h.satisfiesI refl_canonicalRelIS4.refl trans_canonicalRelIS4.trans
      (s := (⟨Λ, hΛ⟩ : CanonicalWorldIS4 P)) fun _ hC ↦ satisfiesI_canonicalValIS4_iff.mpr (hΓΛ hC)
/-- Soundness and strong completeness of `DerivesIS4` over $\mathsf{S4}$ Kripke frames:
`DerivesIS4 Γ A ↔ EntailsIS4 Γ A`. -/
theorem derivesIS4_iff_entailsIS4 : DerivesIS4 Γ A ↔ EntailsIS4 Γ A :=
  ⟨DerivesIS4.entailsIS4, derivesIS4_of_entailsIS4⟩
/-- Semantic entailment compactness for Case I $\mathsf{S4}$. -/
theorem entailsIS4_iff_exists_finset : EntailsIS4 Γ A ↔ ∃ Γ₀ : Finset (ModalWeakKleeneFormula P),
    (↑Γ₀ : Set (ModalWeakKleeneFormula P)) ⊆ Γ ∧ EntailsIS4 (↑Γ₀) A := by
  simp_rw [← derivesIS4_iff_entailsIS4]; exact derivesIS4_iff_exists_finset
end CompletenessIS4

/-- No modal formula is derivable from `∅` in Case I $\mathsf{S4}$ (`DerivesIS4`). -/
theorem not_derivesIS4_empty (A : ModalWeakKleeneFormula P) : ¬ DerivesIS4 ∅ A :=
  fun h ↦ not_entailsIS4_empty A h.entailsIS4
/-- Over a nonempty variable carrier `P`, `∅` is syntactically consistent in `DerivesIS4`. -/
theorem isConsistentIS4_empty [Nonempty P] :
    IsConsistentIS4 (∅ : Set (ModalWeakKleeneFormula P)) :=
  let ⟨p₀⟩ := ‹Nonempty P›
  isConsistentIS4_iff_exists_not_derivesIS4.mpr ⟨var p₀, not_derivesIS4_empty (var p₀)⟩
/-- Over a nonempty variable carrier `P`, `∅` is a maximal consistent set in `DerivesIS4`. -/
theorem isMCSIS4_empty [Nonempty P] : IsMCSIS4 (∅ : Set (ModalWeakKleeneFormula P)) :=
  ⟨isConsistentIS4_empty, fun A hA ↦ False.elim (not_derivesIS4_empty A hA), by simp⟩

end ModalWeakKleeneFormula

end Papers.arxiv_2209_13079
