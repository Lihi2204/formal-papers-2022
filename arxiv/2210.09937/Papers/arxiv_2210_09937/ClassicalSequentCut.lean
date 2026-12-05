module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, "Wijesekera-style
   constructive modal logics", arXiv:2210.09937, https://arxiv.org/abs/2210.09937. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09937.Syntax
public import Papers.arxiv_2210_09937.ClassicalSequent

import Papers.arxiv_2210_09937.ClassicalSequentInvertibility
import Papers.arxiv_2210_09937.ClassicalSequentContraction
import Mathlib.Data.Multiset.ZeroCons

/-!
# Cut Elimination for Classical G3 Modal Sequent Calculi

Admissibility of the cut rule for all fourteen classical G3-style modal sequent calculi
`CSeqDeriv` (`arXiv:2210.09937`, Sec. 2).

## Main declarations

- `Papers.arxiv_2210_09937.CSeqDeriv.cut`,
  `Papers.arxiv_2210_09937.CSeqProvable.cut`: cut admissibility for `G_L` via double induction
  on cut-formula complexity and derivation-height sum.

## Source correspondence

- Cut admissibility for classical G3 modal calculi `G_L` (Sec. 2):
  `CSeqDeriv.cut`, `CSeqProvable.cut`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Multiset, System Classifier, and Structural Helpers -/

private local instance instMultisetAddAssoc {α : Type u} :
    Std.Associative (α := Multiset α) (· + ·) :=
  ⟨Multiset.add_assoc⟩

private local instance instMultisetAddComm {α : Type u} :
    Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨Multiset.add_comm⟩

section Helpers

variable {Atm : Type u} {L : ModalSystem}

private lemma box_inj {a b : Form Atm} (h : Form.box a = Form.box b) : a = b :=
  Form.box.inj h

private lemma dia_inj {a b : Form Atm} (h : Form.dia a = Form.dia b) : a = b :=
  Form.dia.inj h

private lemma hasRuleP_of_not_hasC_hasD {L : ModalSystem}
    (hnc : L.hasC = false) (hd : L.hasD = true) : L.hasRuleP = true := by
  cases L <;> first | exact absurd hnc (by decide) | exact absurd hd (by decide) | decide

private lemma not_hasC_of_hasRuleP {L : ModalSystem} (hp : L.hasRuleP = true) :
    L.hasC = false := by
  cases L <;> first | exact absurd hp (by decide) | decide

private lemma hasEffectiveP_of_hasRuleP {L : ModalSystem} (hp : L.hasRuleP = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd hp (by decide) | decide

private lemma hasEffectiveP_of_hasD {L : ModalSystem} (hd : L.hasD = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd hd (by decide) | decide

private lemma hasEffectiveD_of_hasD {L : ModalSystem} (hd : L.hasD = true) :
    L.hasEffectiveD = true := by
  cases L <;> first | exact absurd hd (by decide) | decide

private lemma multiset_eq_zero_or_cons {α : Type u} (s : Multiset α) :
    s = 0 ∨ ∃ a t, s = a ::ₘ t :=
  Multiset.induction_on s (Or.inl rfl) fun a t _ ↦ Or.inr ⟨a, t, rfl⟩

private lemma multiset_cons_eq_cons_split {α : Type u} [DecidableEq α] {x y : α}
    {s t : Multiset α} (h : x ::ₘ s = y ::ₘ t) :
    (x = y ∧ s = t) ∨ (y ∈ s ∧ s = y ::ₘ t.erase x ∧ t = x ::ₘ t.erase x) := by
  by_cases hxy : x = y
  · subst hxy
    exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hx : x ∈ y ::ₘ t := h ▸ Multiset.mem_cons_self x s
    have hxt : x ∈ t := (Multiset.mem_cons.mp hx).resolve_left hxy
    have hy : y ∈ x ::ₘ s := h.symm ▸ Multiset.mem_cons_self y t
    have hys : y ∈ s := (Multiset.mem_cons.mp hy).resolve_left (Ne.symm hxy)
    have hs : s = y ::ₘ t.erase x := by
      have he := congrArg (·.erase x) h
      rwa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxy)] at he
    exact Or.inr ⟨hys, hs, (Multiset.cons_erase hxt).symm⟩

private lemma multiset_cons_eq_two_cons_split {α : Type u} [DecidableEq α] {x y z : α}
    {s t : Multiset α} (h : x ::ₘ s = y ::ₘ z ::ₘ t) :
    (x = y ∧ s = z ::ₘ t) ∨ (x = z ∧ s = y ::ₘ t) ∨
      (x ∈ t ∧ s = y ::ₘ z ::ₘ t.erase x) := by
  by_cases hxy : x = y
  · subst hxy; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · by_cases hxz : x = z
    · subst hxz
      rw [Multiset.cons_swap y x t] at h
      exact Or.inr (Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩)
    · have hx : x ∈ y ::ₘ z ::ₘ t := h ▸ Multiset.mem_cons_self x s
      have hxt : x ∈ t :=
        ((Multiset.mem_cons.mp ((Multiset.mem_cons.mp hx).resolve_left hxy)).resolve_left hxz)
      have he := congrArg (·.erase x) h
      rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxy),
        Multiset.erase_cons_tail _ (Ne.symm hxz)] at he
      exact Or.inr (Or.inr ⟨hxt, he⟩)

private lemma multiset_cons_eq_add_map_split [DecidableEq Atm] {x : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} {f : Form Atm → Form Atm}
    (h : x ::ₘ Γ = Λ.map f + Γ') :
    (x ∈ Γ' ∧ Γ = Λ.map f + Γ'.erase x) ∨
      (∃ y ∈ Λ, x = f y ∧ Γ = (Λ.erase y).map f + Γ') := by
  have hx : x ∈ Λ.map f + Γ' := h ▸ Multiset.mem_cons_self x Γ
  rcases Multiset.mem_add.mp hx with hxMap | hxΓ'
  · obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hxMap
    have hmap : Λ.map f = f y ::ₘ (Λ.erase y).map f := by
      conv_lhs => rw [← Multiset.cons_erase hy, Multiset.map_cons]
    rw [hmap, hxy, Multiset.cons_add] at h
    exact Or.inr ⟨y, hy, hxy.symm, (Multiset.cons_inj_right x).mp h⟩
  · have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'] at he
    exact Or.inl ⟨hxΓ', he⟩

private lemma multiset_cons_eq_cons_add_map_split [DecidableEq Atm] {x p : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} {f : Form Atm → Form Atm}
    (h : x ::ₘ Γ = p ::ₘ (Λ.map f + Γ')) :
    (x = p ∧ Γ = Λ.map f + Γ') ∨
      (x ∈ Γ' ∧ Γ = p ::ₘ (Λ.map f + Γ'.erase x)) ∨
      (∃ y ∈ Λ, x = f y ∧ Γ = p ::ₘ ((Λ.erase y).map f + Γ')) := by
  by_cases hxp : x = p
  · subst hxp; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hx : x ∈ p ::ₘ (Λ.map f + Γ') := h ▸ Multiset.mem_cons_self x Γ
    have hx' : x ∈ Λ.map f + Γ' := (Multiset.mem_cons.mp hx).resolve_left hxp
    have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxp)] at he
    rcases Multiset.mem_add.mp hx' with hxMap | hxΓ'
    · obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hxMap
      have hmap : Λ.map f = f y ::ₘ (Λ.erase y).map f := by
        conv_lhs => rw [← Multiset.cons_erase hy, Multiset.map_cons]
      rw [hmap, hxy, Multiset.cons_add, Multiset.erase_cons_head] at he
      exact Or.inr (Or.inr ⟨y, hy, hxy.symm, he⟩)
    · rw [Multiset.erase_add_right_pos _ hxΓ'] at he
      exact Or.inr (Or.inl ⟨hxΓ', he⟩)

private lemma multiset_cons_eq_two_cons_add_map_split [DecidableEq Atm] {x p q : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} {f : Form Atm → Form Atm}
    (h : x ::ₘ Γ = p ::ₘ q ::ₘ (Λ.map f + Γ')) :
    (x = p ∧ Γ = q ::ₘ (Λ.map f + Γ')) ∨
      (x = q ∧ Γ = p ::ₘ (Λ.map f + Γ')) ∨
      (x ∈ Γ' ∧ Γ = p ::ₘ q ::ₘ (Λ.map f + Γ'.erase x)) ∨
      (∃ y ∈ Λ, x = f y ∧ Γ = p ::ₘ q ::ₘ ((Λ.erase y).map f + Γ')) := by
  by_cases hxp : x = p
  · subst hxp; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have h1 : x ::ₘ Γ.erase p = q ::ₘ (Λ.map f + Γ') := by
      have hp : p ∈ x ::ₘ Γ := h ▸ Multiset.mem_cons_self p _
      have he := congrArg (·.erase p) h
      rwa [Multiset.erase_cons_tail _ hxp, Multiset.erase_cons_head] at he
    have hpΓ : p ∈ Γ := by
      have hp : p ∈ x ::ₘ Γ := h ▸ Multiset.mem_cons_self p _
      exact (Multiset.mem_cons.mp hp).resolve_left (Ne.symm hxp)
    have hce := Multiset.cons_erase hpΓ
    rcases multiset_cons_eq_cons_add_map_split h1 with
      ⟨rfl, hrest⟩ | ⟨hxΓ', hrest⟩ | ⟨y, hy, rfl, hrest⟩
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [← hce, hrest]
    · refine Or.inr (Or.inr (Or.inl ⟨hxΓ', ?_⟩))
      rw [← hce, hrest, Multiset.cons_swap p q]
    · refine Or.inr (Or.inr (Or.inr ⟨y, hy, rfl, ?_⟩))
      rw [← hce, hrest, Multiset.cons_swap p q]

private lemma mkH_L {n : ℕ} {Γ Γ' Δ : Multiset (Form Atm)}
    (hΓ : Γ = Γ') (d' : CSeqDeriv L Γ' Δ) (hd' : d'.height ≤ n) :
    CSeqProvableH L n Γ Δ := by
  subst hΓ; exact ⟨d', hd'⟩

private lemma mkH_R {n : ℕ} {Γ Δ Δ' : Multiset (Form Atm)}
    (hΔ : Δ = Δ') (d' : CSeqDeriv L Γ Δ') (hd' : d'.height ≤ n) :
    CSeqProvableH L n Γ Δ := by
  subst hΔ; exact ⟨d', hd'⟩

private lemma mkP {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (h : CSeqProvable L Γ₂ Δ₂) :
    CSeqProvable L Γ₁ Δ₁ := by
  subst hΓ; subst hΔ; exact h

private lemma prov_wkL {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h : CSeqProvable L Γ Δ) : CSeqProvable L (A ::ₘ Γ) Δ :=
  let ⟨d⟩ := h; ⟨(CSeqDeriv.hp_Lwk A d).1⟩

private lemma prov_wkR {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h : CSeqProvable L Γ Δ) : CSeqProvable L Γ (A ::ₘ Δ) :=
  let ⟨d⟩ := h; ⟨(CSeqDeriv.hp_Rwk A d).1⟩

private lemma prov_wkL_add (Γ₁ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L Γ Δ) : CSeqProvable L (Γ₁ + Γ) Δ := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Lwk_add Γ₁ ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma prov_wkR_add (Δ₁ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L Γ Δ) : CSeqProvable L Γ (Δ₁ + Δ) := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Rwk_add Δ₁ ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma prov_ctrL {Γ Δ : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L (A ::ₘ A ::ₘ Γ) Δ) : CSeqProvable L (A ::ₘ Γ) Δ := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Lctr ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma prov_ctrR {Γ Δ : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L Γ (A ::ₘ A ::ₘ Δ)) : CSeqProvable L Γ (A ::ₘ Δ) := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Rctr ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma prov_ctrL_add (Γ₀ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L (Γ₀ + Γ₀ + Γ) Δ) : CSeqProvable L (Γ₀ + Γ) Δ := by
  induction Γ₀ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons a s ih =>
    have h1 : CSeqProvable L (a ::ₘ a ::ₘ (s + s + Γ)) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl h
    have h2 : CSeqProvable L (s + s + (a ::ₘ Γ)) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (prov_ctrL h1)
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (ih h2)

private lemma prov_ctrR_add (Δ₀ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L Γ (Δ₀ + Δ₀ + Δ)) : CSeqProvable L Γ (Δ₀ + Δ) := by
  induction Δ₀ using Multiset.induction_on generalizing Δ with
  | empty => simpa using h
  | cons a s ih =>
    have h1 : CSeqProvable L Γ (a ::ₘ a ::ₘ (s + s + Δ)) :=
      mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) h
    have h2 : CSeqProvable L Γ (s + s + (a ::ₘ Δ)) :=
      mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (prov_ctrR h1)
    exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (ih h2)

private lemma prov_impL_L {Γ Γ' Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L (Γ + Γ') ((A ::ₘ Δ) + Δ'))
    (h₂ : CSeqProvable L ((B ::ₘ Γ) + Γ') (Δ + Δ')) :
    CSeqProvable L ((A.imp B ::ₘ Γ) + Γ') (Δ + Δ') := by
  simp only [Multiset.cons_add] at h₁ h₂ ⊢
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂; exact ⟨.impL d₁ d₂⟩

private lemma prov_impR_L {Γ Γ' Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvable L ((A ::ₘ Γ) + Γ') ((B ::ₘ Δ) + Δ')) :
    CSeqProvable L (Γ + Γ') ((A.imp B ::ₘ Δ) + Δ') := by
  simp only [Multiset.cons_add] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.impR d⟩

private lemma prov_andR_L {Γ Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L Γ ((A ::ₘ Δ) + Δ')) (h₂ : CSeqProvable L Γ ((B ::ₘ Δ) + Δ')) :
    CSeqProvable L Γ ((A.and B ::ₘ Δ) + Δ') := by
  simp only [Multiset.cons_add] at h₁ h₂ ⊢
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂; exact ⟨.andR d₁ d₂⟩

private lemma prov_andL_L {Γ Γ' Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvable L ((A ::ₘ B ::ₘ Γ) + Γ') Δ) : CSeqProvable L ((A.and B ::ₘ Γ) + Γ') Δ := by
  simp only [Multiset.cons_add] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.andL d⟩

private lemma prov_orR_L {Γ Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvable L Γ ((A ::ₘ B ::ₘ Δ) + Δ')) : CSeqProvable L Γ ((A.or B ::ₘ Δ) + Δ') := by
  simp only [Multiset.cons_add] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.orR d⟩

private lemma prov_orL_L {Γ Γ' Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L ((A ::ₘ Γ) + Γ') Δ) (h₂ : CSeqProvable L ((B ::ₘ Γ) + Γ') Δ) :
    CSeqProvable L ((A.or B ::ₘ Γ) + Γ') Δ := by
  simp only [Multiset.cons_add] at h₁ h₂ ⊢; obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂; exact ⟨.orL d₁ d₂⟩

private lemma prov_tBox_L (ht : L.hasT = true) {Γ Γ' Δ : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L ((.box A ::ₘ A ::ₘ Γ) + Γ') Δ) :
    CSeqProvable L ((.box A ::ₘ Γ) + Γ') Δ := by
  simp only [Multiset.cons_add] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.tBox ht _ _ d⟩

private lemma prov_tDia_L (ht : L.hasT = true) {Γ Δ Δ' : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L Γ ((.dia A ::ₘ A ::ₘ Δ) + Δ')) :
    CSeqProvable L Γ ((.dia A ::ₘ Δ) + Δ') := by
  simp only [Multiset.cons_add] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.tDia ht _ _ d⟩

private lemma prov_impL_R {Γ Γ' Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L (Γ + Γ') (Δ + (A ::ₘ Δ')))
    (h₂ : CSeqProvable L (Γ + (B ::ₘ Γ')) (Δ + Δ')) :
    CSeqProvable L (Γ + (A.imp B ::ₘ Γ')) (Δ + Δ') := by
  simp only [Multiset.add_cons] at h₁ h₂ ⊢
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂; exact ⟨.impL d₁ d₂⟩

private lemma prov_impR_R {Γ Γ' Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvable L (Γ + (A ::ₘ Γ')) (Δ + (B ::ₘ Δ'))) :
    CSeqProvable L (Γ + Γ') (Δ + (A.imp B ::ₘ Δ')) := by
  simp only [Multiset.add_cons] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.impR d⟩

private lemma prov_andR_R {Γ Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L Γ (Δ + (A ::ₘ Δ'))) (h₂ : CSeqProvable L Γ (Δ + (B ::ₘ Δ'))) :
    CSeqProvable L Γ (Δ + (A.and B ::ₘ Δ')) := by
  simp only [Multiset.add_cons] at h₁ h₂ ⊢
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂; exact ⟨.andR d₁ d₂⟩

private lemma prov_andL_R {Γ Γ' Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvable L (Γ + (A ::ₘ B ::ₘ Γ')) Δ) : CSeqProvable L (Γ + (A.and B ::ₘ Γ')) Δ := by
  simp only [Multiset.add_cons] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.andL d⟩

private lemma prov_orR_R {Γ Δ Δ' : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvable L Γ (Δ + (A ::ₘ B ::ₘ Δ'))) : CSeqProvable L Γ (Δ + (A.or B ::ₘ Δ')) := by
  simp only [Multiset.add_cons] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.orR d⟩

private lemma prov_orL_R {Γ Γ' Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L (Γ + (A ::ₘ Γ')) Δ) (h₂ : CSeqProvable L (Γ + (B ::ₘ Γ')) Δ) :
    CSeqProvable L (Γ + (A.or B ::ₘ Γ')) Δ := by
  simp only [Multiset.add_cons] at h₁ h₂ ⊢; obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂; exact ⟨.orL d₁ d₂⟩

private lemma prov_tBox_R (ht : L.hasT = true) {Γ Γ' Δ : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L (Γ + (.box A ::ₘ A ::ₘ Γ')) Δ) :
    CSeqProvable L (Γ + (.box A ::ₘ Γ')) Δ := by
  simp only [Multiset.add_cons] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.tBox ht _ _ d⟩

private lemma prov_tDia_R (ht : L.hasT = true) {Γ Δ Δ' : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L Γ (Δ + (.dia A ::ₘ A ::ₘ Δ'))) :
    CSeqProvable L Γ (Δ + (.dia A ::ₘ Δ')) := by
  simp only [Multiset.add_cons] at h ⊢; obtain ⟨d⟩ := h; exact ⟨.tDia ht _ _ d⟩

private lemma prov_tBox_add (ht : L.hasT = true) (S : Multiset (Form Atm))
    {Γ Δ : Multiset (Form Atm)} (h : CSeqProvable L (S + (boxMultiset S + Γ)) Δ) :
    CSeqProvable L (boxMultiset S + Γ) Δ := by
  induction S using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons a S ih =>
    have h1 : CSeqProvable L (.box a ::ₘ a ::ₘ (S + (boxMultiset S + Γ))) Δ :=
      mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl h
    obtain ⟨d⟩ := h1
    have h2 : CSeqProvable L (S + (boxMultiset S + (.box a ::ₘ Γ))) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl ⟨CSeqDeriv.tBox ht _ _ d⟩
    exact mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
      rfl (ih h2)

private lemma prov_tDia_add (ht : L.hasT = true) (S : Multiset (Form Atm))
    {Γ Δ : Multiset (Form Atm)} (h : CSeqProvable L Γ (S + (diaMultiset S + Δ))) :
    CSeqProvable L Γ (diaMultiset S + Δ) := by
  induction S using Multiset.induction_on generalizing Δ with
  | empty => simpa using h
  | cons a S ih =>
    have h1 : CSeqProvable L Γ (.dia a ::ₘ a ::ₘ (S + (diaMultiset S + Δ))) :=
      mkP rfl (by rw [diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl) h
    obtain ⟨d⟩ := h1
    have h2 : CSeqProvable L Γ (S + (diaMultiset S + (.dia a ::ₘ Δ))) :=
      mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) ⟨CSeqDeriv.tDia ht _ _ d⟩
    exact mkP rfl (by rw [diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
      (ih h2)

end Helpers

/-! ### Cut Elimination for Classical G3 Sequent Calculi -/

namespace CSeqDeriv

section CutElimination

variable {Atm : Type u} {L : ModalSystem}

private inductive BoxLeftPrem {Atm : Type u} (L : ModalSystem) (C : Form Atm) :
    Multiset (Form Atm) → Multiset (Form Atm) → Type u where
  | mBox (hnc : L.hasC = false) (Γ₁ Δ₁ : Multiset (Form Atm)) (A₀ : Form Atm) :
      CSeqDeriv L {A₀} {C} → BoxLeftPrem L C (.box A₀ ::ₘ Γ₁) Δ₁
  | dualOrM (hnc : L.hasC = false) (Γ₁ Δ₁ : Multiset (Form Atm)) (Y : Form Atm) :
      CSeqDeriv L 0 {C, Y} → BoxLeftPrem L C Γ₁ (.dia Y ::ₘ Δ₁)
  | cBox (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (A₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ Γ₀) (C ::ₘ Δ₀) →
      BoxLeftPrem L C (.box A₀ ::ₘ (boxMultiset Γ₀ + Γ₁)) (diaMultiset Δ₀ + Δ₁)
  | dualOrC (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (Y : Form Atm) : CSeqDeriv L 0 (C ::ₘ Y ::ₘ Δ₀) →
      BoxLeftPrem L C Γ₁ (.dia Y ::ₘ (diaMultiset Δ₀ + Δ₁))
  | kBox (hc : L.hasC = true) (hn : L.hasN = true) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm)) :
      CSeqDeriv L Γ₀ (C ::ₘ Δ₀) → BoxLeftPrem L C (boxMultiset Γ₀ + Γ₁) (diaMultiset Δ₀ + Δ₁)
  | nBox (hnc : L.hasC = false) (hn : L.hasN = true) (Γ₁ Δ₁ : Multiset (Form Atm)) :
      CSeqDeriv L 0 {C} → BoxLeftPrem L C Γ₁ Δ₁

private inductive DiaRightPrem {Atm : Type u} (L : ModalSystem) (C : Form Atm) :
    Multiset (Form Atm) → Multiset (Form Atm) → Type u where
  | mDia (hnc : L.hasC = false) (Γ₂ Δ₂ : Multiset (Form Atm)) (B₀ : Form Atm) :
      CSeqDeriv L {C} {B₀} → DiaRightPrem L C Γ₂ (.dia B₀ ::ₘ Δ₂)
  | dualAndM (hnc : L.hasC = false) (Γ₂ Δ₂ : Multiset (Form Atm)) (X : Form Atm) :
      CSeqDeriv L {X, C} 0 → DiaRightPrem L C (.box X ::ₘ Γ₂) Δ₂
  | cDia (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm))
      (B₀ : Form Atm) : CSeqDeriv L (C ::ₘ Γ₀) (B₀ ::ₘ Δ₀) →
      DiaRightPrem L C (boxMultiset Γ₀ + Γ₂) (.dia B₀ ::ₘ (diaMultiset Δ₀ + Δ₂))
  | dualAndC (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₂ : Multiset (Form Atm))
      (X : Form Atm) : CSeqDeriv L (X ::ₘ C ::ₘ Γ₀) 0 →
      DiaRightPrem L C (.box X ::ₘ (boxMultiset Γ₀ + Γ₂)) Δ₂
  | kDia (hc : L.hasC = true) (hn : L.hasN = true) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm)) :
      CSeqDeriv L (C ::ₘ Γ₀) Δ₀ → DiaRightPrem L C (boxMultiset Γ₀ + Γ₂) (diaMultiset Δ₀ + Δ₂)
  | nDia (hnc : L.hasC = false) (hn : L.hasN = true) (Γ₂ Δ₂ : Multiset (Form Atm)) :
      CSeqDeriv L {C} 0 → DiaRightPrem L C Γ₂ Δ₂

private inductive BoxRightPrem {Atm : Type u} (L : ModalSystem) (C : Form Atm) :
    Multiset (Form Atm) → Multiset (Form Atm) → Type u where
  | mBox (hnc : L.hasC = false) (Γ₂ Δ₂ : Multiset (Form Atm)) (B₀ : Form Atm) :
      CSeqDeriv L {C} {B₀} → BoxRightPrem L C Γ₂ (.box B₀ ::ₘ Δ₂)
  | dualAndM (hnc : L.hasC = false) (Γ₂ Δ₂ : Multiset (Form Atm)) (Y : Form Atm) :
      CSeqDeriv L {C, Y} 0 → BoxRightPrem L C (.dia Y ::ₘ Γ₂) Δ₂
  | pBox (hp : L.hasRuleP = true) (Γ₂ Δ₂ : Multiset (Form Atm)) :
      CSeqDeriv L {C} 0 → BoxRightPrem L C Γ₂ Δ₂
  | dRule (hnc : L.hasC = false) (hd : L.hasD = true) (Γ₂ Δ₂ : Multiset (Form Atm))
      (B₀ : Form Atm) : CSeqDeriv L {C} {B₀} → BoxRightPrem L C Γ₂ (.dia B₀ ::ₘ Δ₂)
  | dBox (hnc : L.hasC = false) (hd : L.hasD = true) (Γ₂ Δ₂ : Multiset (Form Atm))
      (X : Form Atm) : CSeqDeriv L {C, X} 0 → BoxRightPrem L C (.box X ::ₘ Γ₂) Δ₂
  | cBoxHead (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm))
      (B₀ : Form Atm) : CSeqDeriv L (C ::ₘ Γ₀) (B₀ ::ₘ Δ₀) →
      BoxRightPrem L C (boxMultiset Γ₀ + Γ₂) (.box B₀ ::ₘ (diaMultiset Δ₀ + Δ₂))
  | cBoxTail (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm))
      (A₀ B₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ C ::ₘ Γ₀) (B₀ ::ₘ Δ₀) →
      BoxRightPrem L C (.box A₀ ::ₘ (boxMultiset Γ₀ + Γ₂)) (.box B₀ ::ₘ (diaMultiset Δ₀ + Δ₂))
  | cDia (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm))
      (A₀ B₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ C ::ₘ Γ₀) (B₀ ::ₘ Δ₀) →
      BoxRightPrem L C (.dia A₀ ::ₘ (boxMultiset Γ₀ + Γ₂)) (.dia B₀ ::ₘ (diaMultiset Δ₀ + Δ₂))
  | dualAndCHead (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₂ : Multiset (Form Atm))
      (Y : Form Atm) : CSeqDeriv L (C ::ₘ Y ::ₘ Γ₀) 0 →
      BoxRightPrem L C (.dia Y ::ₘ (boxMultiset Γ₀ + Γ₂)) Δ₂
  | dualAndCTail (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₂ Δ₂ : Multiset (Form Atm))
      (X Y : Form Atm) : CSeqDeriv L (X ::ₘ Y ::ₘ C ::ₘ Γ₀) 0 →
      BoxRightPrem L C (.box X ::ₘ .dia Y ::ₘ (boxMultiset Γ₀ + Γ₂)) Δ₂
  | kBox (hc : L.hasC = true) (hn : L.hasN = true) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm))
      (B₀ : Form Atm) : CSeqDeriv L (C ::ₘ Γ₀) (B₀ ::ₘ Δ₀) →
      BoxRightPrem L C (boxMultiset Γ₀ + Γ₂) (.box B₀ ::ₘ (diaMultiset Δ₀ + Δ₂))
  | kDia (hc : L.hasC = true) (hn : L.hasN = true) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm))
      (A₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ C ::ₘ Γ₀) Δ₀ →
      BoxRightPrem L C (.dia A₀ ::ₘ (boxMultiset Γ₀ + Γ₂)) (diaMultiset Δ₀ + Δ₂)
  | cdRule (hc : L.hasC = true) (hd : L.hasD = true) (Γ₀ Γ₂ Δ₀ Δ₂ : Multiset (Form Atm)) :
      CSeqDeriv L (C ::ₘ Γ₀) Δ₀ → BoxRightPrem L C (boxMultiset Γ₀ + Γ₂) (diaMultiset Δ₀ + Δ₂)

private inductive DiaLeftPrem {Atm : Type u} (L : ModalSystem) (C : Form Atm) :
    Multiset (Form Atm) → Multiset (Form Atm) → Type u where
  | mDia (hnc : L.hasC = false) (Γ₁ Δ₁ : Multiset (Form Atm)) (A₀ : Form Atm) :
      CSeqDeriv L {A₀} {C} → DiaLeftPrem L C (.dia A₀ ::ₘ Γ₁) Δ₁
  | dualOrM (hnc : L.hasC = false) (Γ₁ Δ₁ : Multiset (Form Atm)) (X : Form Atm) :
      CSeqDeriv L 0 {C, X} → DiaLeftPrem L C Γ₁ (.box X ::ₘ Δ₁)
  | pDia (hp : L.hasRuleP = true) (Γ₁ Δ₁ : Multiset (Form Atm)) :
      CSeqDeriv L 0 {C} → DiaLeftPrem L C Γ₁ Δ₁
  | dRule (hnc : L.hasC = false) (hd : L.hasD = true) (Γ₁ Δ₁ : Multiset (Form Atm))
      (A₀ : Form Atm) : CSeqDeriv L {A₀} {C} → DiaLeftPrem L C (.box A₀ ::ₘ Γ₁) Δ₁
  | dDia (hnc : L.hasC = false) (hd : L.hasD = true) (Γ₁ Δ₁ : Multiset (Form Atm))
      (Y : Form Atm) : CSeqDeriv L 0 {C, Y} → DiaLeftPrem L C Γ₁ (.dia Y ::ₘ Δ₁)
  | cDiaHead (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (A₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ Γ₀) (C ::ₘ Δ₀) →
      DiaLeftPrem L C (.dia A₀ ::ₘ (boxMultiset Γ₀ + Γ₁)) (diaMultiset Δ₀ + Δ₁)
  | cDiaTail (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (A₀ B₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ Γ₀) (B₀ ::ₘ C ::ₘ Δ₀) →
      DiaLeftPrem L C (.dia A₀ ::ₘ (boxMultiset Γ₀ + Γ₁)) (.dia B₀ ::ₘ (diaMultiset Δ₀ + Δ₁))
  | cBox (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (A₀ B₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ Γ₀) (B₀ ::ₘ C ::ₘ Δ₀) →
      DiaLeftPrem L C (.box A₀ ::ₘ (boxMultiset Γ₀ + Γ₁)) (.box B₀ ::ₘ (diaMultiset Δ₀ + Δ₁))
  | dualOrCHead (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (X : Form Atm) : CSeqDeriv L 0 (C ::ₘ X ::ₘ Δ₀) →
      DiaLeftPrem L C Γ₁ (.box X ::ₘ (diaMultiset Δ₀ + Δ₁))
  | dualOrCTail (hc : L.hasC = true) (hnn : L.hasN = false) (Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (X Y : Form Atm) : CSeqDeriv L 0 (X ::ₘ Y ::ₘ C ::ₘ Δ₀) →
      DiaLeftPrem L C Γ₁ (.box X ::ₘ .dia Y ::ₘ (diaMultiset Δ₀ + Δ₁))
  | kDia (hc : L.hasC = true) (hn : L.hasN = true) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (A₀ : Form Atm) : CSeqDeriv L (A₀ ::ₘ Γ₀) (C ::ₘ Δ₀) →
      DiaLeftPrem L C (.dia A₀ ::ₘ (boxMultiset Γ₀ + Γ₁)) (diaMultiset Δ₀ + Δ₁)
  | kBox (hc : L.hasC = true) (hn : L.hasN = true) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm))
      (B₀ : Form Atm) : CSeqDeriv L Γ₀ (B₀ ::ₘ C ::ₘ Δ₀) →
      DiaLeftPrem L C (boxMultiset Γ₀ + Γ₁) (.box B₀ ::ₘ (diaMultiset Δ₀ + Δ₁))
  | cdRule (hc : L.hasC = true) (hd : L.hasD = true) (Γ₀ Γ₁ Δ₀ Δ₁ : Multiset (Form Atm)) :
      CSeqDeriv L Γ₀ (C ::ₘ Δ₀) → DiaLeftPrem L C (boxMultiset Γ₀ + Γ₁) (diaMultiset Δ₀ + Δ₁)

private theorem cut_left_elim {Γ Γ' Δ Δ' : Multiset (Form Atm)} {A : Form Atm}
    (d₁ : CSeqDeriv L Γ (A ::ₘ Δ))
    (cutH : ∀ {m₁ : ℕ} {Γ₁ Δ₁ : Multiset (Form Atm)},
      m₁ < d₁.height → CSeqProvableH L m₁ Γ₁ (A ::ₘ Δ₁) →
      CSeqProvable L (Γ₁ + Γ') (Δ₁ + Δ'))
    (onInit : ∀ {Γ₁ : Multiset (Form Atm)} {p : Atm}, A = .var p → Γ = .var p ::ₘ Γ₁ →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onImpR : ∀ {X Y : Form Atm}, A = .imp X Y → CSeqDeriv L (X ::ₘ Γ) (Y ::ₘ Δ) →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onAndR : ∀ {X Y : Form Atm}, A = .and X Y → CSeqDeriv L Γ (X ::ₘ Δ) →
      CSeqDeriv L Γ (Y ::ₘ Δ) → CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onOrR : ∀ {X Y : Form Atm}, A = .or X Y → CSeqDeriv L Γ (X ::ₘ Y ::ₘ Δ) →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onTDia : ∀ {C : Form Atm}, L.hasT = true → A = .dia C →
      ∀ d₀ : CSeqDeriv L Γ (.dia C ::ₘ C ::ₘ Δ), d₀.height < d₁.height →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onBox : ∀ {C : Form Atm}, A = .box C → BoxLeftPrem L C Γ Δ →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onDia : ∀ {C : Form Atm}, A = .dia C → DiaLeftPrem L C Γ Δ →
      CSeqProvable L (Γ + Γ') (Δ + Δ')) :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  classical
  generalize hΔ₀ : A ::ₘ Δ = Δ₀ at d₁
  cases d₁ with
  | init Γ₁ Δ₁ p =>
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, _⟩ | ⟨_, hΔ, _⟩
    · exact onInit hEq rfl
    · exact mkP (Multiset.add_comm _ Γ') (by rw [hΔ, Multiset.add_comm])
        (prov_wkL_add Γ' (prov_wkR_add Δ' ⟨.init Γ₁ (Δ₁.erase A) p⟩))
  | botL Γ₁ _ => exact mkP (by rw [Multiset.cons_add]) rfl ⟨.botL (Γ₁ + Γ') (Δ + Δ')⟩
  | impL p₁ p₂ =>
    rename_i _ X _
    exact prov_impL_L
      (cutH (Δ₁ := X ::ₘ Δ) (Nat.lt_succ_of_le (le_max_left _ _))
        (mkH_R (by rw [← hΔ₀, Multiset.cons_swap]) p₁ le_rfl))
      (cutH (Nat.lt_succ_of_le (le_max_right _ _)) (mkH_R hΔ₀ p₂ le_rfl))
  | impR p₀ =>
    rename_i Δ₁ X Y
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, hΔ₁⟩
    · subst hΔ; exact onImpR hEq p₀
    · exact mkP rfl (by rw [hΔ]) (prov_impR_L (cutH (Δ₁ := Y ::ₘ Δ₁.erase A)
        (Nat.lt_succ_self _)
        (mkH_R (by (conv_rhs => rw [hΔ₁]); rw [Multiset.cons_swap]) p₀ le_rfl)))
  | andR p₁ p₂ =>
    rename_i Δ₁ X Y
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, hΔ₁⟩
    · subst hΔ; exact onAndR hEq p₁ p₂
    · exact mkP rfl (by rw [hΔ]) (prov_andR_L
        (cutH (Δ₁ := X ::ₘ Δ₁.erase A) (Nat.lt_succ_of_le (le_max_left _ _))
          (mkH_R (by (conv_rhs => rw [hΔ₁]); rw [Multiset.cons_swap]) p₁ le_rfl))
        (cutH (Δ₁ := Y ::ₘ Δ₁.erase A) (Nat.lt_succ_of_le (le_max_right _ _))
          (mkH_R (by (conv_rhs => rw [hΔ₁]); rw [Multiset.cons_swap]) p₂ le_rfl)))
  | andL p₀ => exact prov_andL_L (cutH (Nat.lt_succ_self _) (mkH_R hΔ₀ p₀ le_rfl))
  | orR p₀ =>
    rename_i Δ₁ X Y
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, hΔ₁⟩
    · subst hΔ; exact onOrR hEq p₀
    · exact mkP rfl (by rw [hΔ]) (prov_orR_L (cutH (Δ₁ := X ::ₘ Y ::ₘ Δ₁.erase A)
        (Nat.lt_succ_self _) (mkH_R (by (conv_rhs => rw [hΔ₁]); rw [Multiset.cons_swap _ X,
          Multiset.cons_swap A Y]) p₀ le_rfl)))
  | orL p₁ p₂ =>
    exact prov_orL_L (cutH (Nat.lt_succ_of_le (le_max_left _ _)) (mkH_R hΔ₀ p₁ le_rfl))
      (cutH (Nat.lt_succ_of_le (le_max_right _ _)) (mkH_R hΔ₀ p₂ le_rfl))
  | mBox hnc Γ₁ Δ₁ p₀ =>
    rename_i A₀ B₀
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, _⟩
    · subst hΔ; exact onBox hEq (.mBox hnc Γ₁ Δ A₀ p₀)
    · exact mkP (by rw [Multiset.cons_add]) (by rw [hΔ, Multiset.cons_add])
        ⟨.mBox hnc (Γ₁ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | mDia hnc Γ₁ Δ₁ p₀ =>
    rename_i A₀ B₀
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, _⟩
    · subst hΔ; exact onDia hEq (.mDia hnc Γ₁ Δ A₀ p₀)
    · exact mkP (by rw [Multiset.cons_add]) (by rw [hΔ, Multiset.cons_add])
        ⟨.mDia hnc (Γ₁ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | dualAndM hnc Γ₁ _ p₀ =>
    exact mkP (by rw [Multiset.cons_add, Multiset.cons_add]) rfl
      ⟨.dualAndM hnc (Γ₁ + Γ') (Δ + Δ') p₀⟩
  | dualOrM hnc _ Δ₁ p₀ =>
    rename_i X Y
    rcases multiset_cons_eq_two_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨hEq, hΔ⟩ | ⟨_, hΔ⟩
    · subst hΔ; exact onBox hEq (.dualOrM hnc Γ Δ₁ Y p₀)
    · subst hΔ; exact onDia hEq (.dualOrM hnc Γ Δ₁ X (by rw [Multiset.pair_comm]; exact p₀))
    · exact mkP rfl (by rw [hΔ, Multiset.cons_add, Multiset.cons_add])
        ⟨.dualOrM hnc (Γ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | cBox hc hnn Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    rename_i A₀ B₀
    rw [diaMultiset_def] at hΔ₀
    rcases multiset_cons_eq_cons_add_map_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ⟩ | ⟨y, hy, hEq, hΔ⟩
    · rw [← diaMultiset_def] at hΔ; subst hΔ; exact onBox hEq (.cBox hc hnn Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀)
    · exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by rw [hΔ, ← diaMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn Γ₀ (Γ₁ + Γ') Δ₀ (Δ₁.erase A + Δ') p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.cBox hc hnn Γ₀ Γ₁ (Δ₀.erase y) Δ₁ A₀ B₀ p₀)
  | cDia hc hnn Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    rename_i A₀ B₀
    rw [diaMultiset_def] at hΔ₀
    rcases multiset_cons_eq_cons_add_map_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ⟩ | ⟨y, hy, hEq, hΔ⟩
    · rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.cDiaHead hc hnn Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀)
    · exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by rw [hΔ, ← diaMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn Γ₀ (Γ₁ + Γ') Δ₀ (Δ₁.erase A + Δ') p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.cDiaTail hc hnn Γ₀ Γ₁ (Δ₀.erase y) Δ₁ A₀ B₀ p₀)
  | dualAndC hc hnn Γ₀ Γ₁ _ p₀ =>
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      ⟨.dualAndC hc hnn Γ₀ (Γ₁ + Γ') (Δ + Δ') p₀⟩
  | dualOrC hc hnn _ Δ₀ Δ₁ p₀ =>
    rename_i X Y
    rw [diaMultiset_def] at hΔ₀
    rcases multiset_cons_eq_two_cons_add_map_split hΔ₀ with
      ⟨hEq, hΔ⟩ | ⟨hEq, hΔ⟩ | ⟨_, hΔ⟩ | ⟨z, hz, hEq, hΔ⟩
    · rw [← diaMultiset_def] at hΔ; subst hΔ; exact onBox hEq (.dualOrC hc hnn Γ Δ₀ Δ₁ Y p₀)
    · rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.dualOrCHead hc hnn Γ Δ₀ Δ₁ X (by rw [Multiset.cons_swap]; exact p₀))
    · exact mkP rfl (by rw [hΔ, ← diaMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.dualOrC hc hnn (Γ + Γ') Δ₀ (Δ₁.erase A + Δ') p₀⟩
    · rw [← Multiset.cons_erase hz] at p₀; rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.dualOrCTail hc hnn Γ (Δ₀.erase z) Δ₁ X Y p₀)
  | kBox hc hn Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    rename_i B₀
    rw [diaMultiset_def] at hΔ₀
    rcases multiset_cons_eq_cons_add_map_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ⟩ | ⟨y, hy, hEq, hΔ⟩
    · rw [← diaMultiset_def] at hΔ; subst hΔ; exact onBox hEq (.kBox hc hn Γ₀ Γ₁ Δ₀ Δ₁ p₀)
    · exact mkP (by ac_rfl)
        (by rw [hΔ, ← diaMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.kBox hc hn Γ₀ (Γ₁ + Γ') Δ₀ (Δ₁.erase A + Δ') p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.kBox hc hn Γ₀ Γ₁ (Δ₀.erase y) Δ₁ B₀ p₀)
  | kDia hc hn Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    rename_i A₀
    rw [diaMultiset_def] at hΔ₀
    rcases multiset_cons_eq_add_map_split hΔ₀ with ⟨_, hΔ⟩ | ⟨y, hy, hEq, hΔ⟩
    · exact mkP (by rw [Multiset.cons_add, Multiset.add_assoc])
        (by rw [hΔ, ← diaMultiset_def, Multiset.add_assoc])
        ⟨.kDia hc hn Γ₀ (Γ₁ + Γ') Δ₀ (Δ₁.erase A + Δ') p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.kDia hc hn Γ₀ Γ₁ (Δ₀.erase y) Δ₁ A₀ p₀)
  | nBox hnc hn _ Δ₁ p₀ =>
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, _⟩
    · subst hΔ; exact onBox hEq (.nBox hnc hn Γ Δ p₀)
    · exact mkP rfl (by rw [hΔ, Multiset.cons_add])
        ⟨.nBox hnc hn (Γ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | nDia hnc hn Γ₁ _ p₀ =>
    exact mkP (by rw [Multiset.cons_add]) rfl ⟨.nDia hnc hn (Γ₁ + Γ') (Δ + Δ') p₀⟩
  | pBox hp Γ₁ _ p₀ =>
    exact mkP (by rw [Multiset.cons_add]) rfl ⟨.pBox hp (Γ₁ + Γ') (Δ + Δ') p₀⟩
  | pDia hp _ Δ₁ p₀ =>
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, _⟩
    · subst hΔ; exact onDia hEq (.pDia hp Γ Δ p₀)
    · exact mkP rfl (by rw [hΔ, Multiset.cons_add]) ⟨.pDia hp (Γ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | dRule hnc hd Γ₁ Δ₁ p₀ =>
    rename_i A₀ _
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, _⟩
    · subst hΔ; exact onDia hEq (.dRule hnc hd Γ₁ Δ A₀ p₀)
    · exact mkP (by rw [Multiset.cons_add]) (by rw [hΔ, Multiset.cons_add])
        ⟨.dRule hnc hd (Γ₁ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | dBox hnc hd Γ₁ _ p₀ =>
    exact mkP (by rw [Multiset.cons_add, Multiset.cons_add]) rfl
      ⟨.dBox hnc hd (Γ₁ + Γ') (Δ + Δ') p₀⟩
  | dDia hnc hd _ Δ₁ p₀ =>
    rename_i X Y
    rcases multiset_cons_eq_two_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨hEq, hΔ⟩ | ⟨_, hΔ⟩
    · subst hΔ; exact onDia hEq (.dDia hnc hd Γ Δ₁ Y p₀)
    · subst hΔ; rw [Multiset.pair_comm] at p₀; exact onDia hEq (.dDia hnc hd Γ Δ₁ X p₀)
    · exact mkP rfl (by rw [hΔ, Multiset.cons_add, Multiset.cons_add])
        ⟨.dDia hnc hd (Γ + Γ') (Δ₁.erase A + Δ') p₀⟩
  | cdRule hc hd Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    rw [diaMultiset_def] at hΔ₀
    rcases multiset_cons_eq_add_map_split hΔ₀ with ⟨_, hΔ⟩ | ⟨y, hy, hEq, hΔ⟩
    · exact mkP (by ac_rfl) (by rw [hΔ, ← diaMultiset_def, Multiset.add_assoc])
        ⟨.cdRule hc hd Γ₀ (Γ₁ + Γ') Δ₀ (Δ₁.erase A + Δ') p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← diaMultiset_def] at hΔ; subst hΔ
      exact onDia hEq (.cdRule hc hd Γ₀ Γ₁ (Δ₀.erase y) Δ₁ p₀)
  | tBox ht₁ _ _ p₀ => exact prov_tBox_L ht₁ (cutH (Nat.lt_succ_self _) (mkH_R hΔ₀ p₀ le_rfl))
  | tDia ht₁ _ Δ₁ p₀ =>
    rename_i X
    rcases multiset_cons_eq_cons_split hΔ₀ with ⟨hEq, hΔ⟩ | ⟨_, hΔ, hΔ₁⟩
    · subst hΔ; exact onTDia ht₁ hEq p₀ (Nat.lt_succ_self _)
    · exact mkP rfl (by rw [hΔ]) (prov_tDia_L ht₁ (cutH (Δ₁ := X.dia ::ₘ X ::ₘ Δ₁.erase A)
        (Nat.lt_succ_self _) (mkH_R (by (conv_rhs => rw [hΔ₁]); rw [Multiset.cons_swap A X.dia,
          Multiset.cons_swap A X]) p₀ le_rfl)))

private theorem cut_right_elim {Γ Γ' Δ Δ' : Multiset (Form Atm)} {A : Form Atm}
    (hMod : (∃ C, A = .box C) ∨ (∃ C, A = .dia C)) (d₂ : CSeqDeriv L (A ::ₘ Γ') Δ')
    (cutH : ∀ {m₂ : ℕ} {Γ₂ Δ₂ : Multiset (Form Atm)},
      m₂ < d₂.height → CSeqProvableH L m₂ (A ::ₘ Γ₂) Δ₂ → CSeqProvable L (Γ + Γ₂) (Δ + Δ₂))
    (onTBox : ∀ {C : Form Atm}, L.hasT = true → A = .box C →
      ∀ d₀ : CSeqDeriv L (.box C ::ₘ C ::ₘ Γ') Δ', d₀.height < d₂.height →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onBox : ∀ {C : Form Atm}, A = .box C → BoxRightPrem L C Γ' Δ' →
      CSeqProvable L (Γ + Γ') (Δ + Δ'))
    (onDia : ∀ {C : Form Atm}, A = .dia C → DiaRightPrem L C Γ' Δ' →
      CSeqProvable L (Γ + Γ') (Δ + Δ')) :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  classical
  generalize hΓ₀ : A ::ₘ Γ' = Γ₀ at d₂
  cases d₂ with
  | init Γ₂ Δ₂ p =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, _⟩ | ⟨_, hΓ, _⟩
    · rcases hMod with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
    · exact mkP (by rw [hΓ, Multiset.add_cons]) (by rw [Multiset.add_cons])
        (prov_wkL_add Γ (prov_wkR_add Δ ⟨.init (Γ₂.erase A) Δ₂ p⟩))
  | botL Γ₂ _ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, _⟩ | ⟨_, hΓ, _⟩
    · rcases hMod with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
    · exact mkP (by rw [hΓ, Multiset.add_cons]) rfl ⟨.botL (Γ + Γ₂.erase A) (Δ + Δ')⟩
  | impL p₁ p₂ =>
    rename_i Γ₂ _ Y
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, _⟩ | ⟨_, hΓ, hΓ₂⟩
    · rcases hMod with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
    · exact mkP (by rw [hΓ]) rfl (prov_impL_R
        (cutH (Γ₂ := Γ₂.erase A) (Nat.lt_succ_of_le (le_max_left _ _))
          (mkH_L hΓ₂.symm p₁ le_rfl))
        (cutH (Γ₂ := Y ::ₘ Γ₂.erase A) (Nat.lt_succ_of_le (le_max_right _ _))
          (mkH_L (by (conv_rhs => rw [hΓ₂]); rw [Multiset.cons_swap]) p₂ le_rfl)))
  | impR p₀ =>
    rename_i _ X _
    exact prov_impR_R (cutH (Γ₂ := X ::ₘ Γ') (Nat.lt_succ_self _)
      (mkH_L (by rw [← hΓ₀, Multiset.cons_swap]) p₀ le_rfl))
  | andR p₁ p₂ =>
    exact prov_andR_R (cutH (Nat.lt_succ_of_le (le_max_left _ _)) (mkH_L hΓ₀ p₁ le_rfl))
      (cutH (Nat.lt_succ_of_le (le_max_right _ _)) (mkH_L hΓ₀ p₂ le_rfl))
  | andL p₀ =>
    rename_i Γ₂ X Y
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, _⟩ | ⟨_, hΓ, hΓ₂⟩
    · rcases hMod with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
    · exact mkP (by rw [hΓ]) rfl (prov_andL_R (cutH (Γ₂ := X ::ₘ Y ::ₘ Γ₂.erase A)
        (Nat.lt_succ_self _) (mkH_L (by (conv_rhs => rw [hΓ₂]); rw [Multiset.cons_swap _ X,
          Multiset.cons_swap A Y]) p₀ le_rfl)))
  | orR p₀ => exact prov_orR_R (cutH (Nat.lt_succ_self _) (mkH_L hΓ₀ p₀ le_rfl))
  | orL p₁ p₂ =>
    rename_i Γ₂ X Y
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, _⟩ | ⟨_, hΓ, hΓ₂⟩
    · rcases hMod with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hEq
    · exact mkP (by rw [hΓ]) rfl (prov_orL_R
        (cutH (Γ₂ := X ::ₘ Γ₂.erase A) (Nat.lt_succ_of_le (le_max_left _ _))
          (mkH_L (by (conv_rhs => rw [hΓ₂]); rw [Multiset.cons_swap]) p₁ le_rfl))
        (cutH (Γ₂ := Y ::ₘ Γ₂.erase A) (Nat.lt_succ_of_le (le_max_right _ _))
          (mkH_L (by (conv_rhs => rw [hΓ₂]); rw [Multiset.cons_swap]) p₂ le_rfl)))
  | mBox hnc Γ₂ Δ₂ p₀ =>
    rename_i _ B₀
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ, _⟩
    · subst hΓ; exact onBox hEq (.mBox hnc Γ' Δ₂ B₀ p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons]) (by rw [Multiset.add_cons])
        ⟨.mBox hnc (Γ + Γ₂.erase A) (Δ + Δ₂) p₀⟩
  | mDia hnc Γ₂ Δ₂ p₀ =>
    rename_i _ B₀
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ, _⟩
    · subst hΓ; exact onDia hEq (.mDia hnc Γ' Δ₂ B₀ p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons]) (by rw [Multiset.add_cons])
        ⟨.mDia hnc (Γ + Γ₂.erase A) (Δ + Δ₂) p₀⟩
  | dualAndM hnc Γ₂ _ p₀ =>
    rename_i X Y
    rcases multiset_cons_eq_two_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨hEq, hΓ⟩ | ⟨_, hΓ⟩
    · subst hΓ; exact onBox hEq (.dualAndM hnc Γ₂ Δ' Y p₀)
    · subst hΓ; exact onDia hEq (.dualAndM hnc Γ₂ Δ' X p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons, Multiset.add_cons]) rfl
        ⟨.dualAndM hnc (Γ + Γ₂.erase A) (Δ + Δ') p₀⟩
  | dualOrM hnc _ Δ₂ p₀ =>
    exact mkP rfl (by rw [Multiset.add_cons, Multiset.add_cons])
      ⟨.dualOrM hnc (Γ + Γ') (Δ + Δ₂) p₀⟩
  | cBox hc hnn Γ₀ Γ₂ Δ₀ Δ₂ p₀ =>
    rename_i A₀ B₀
    rw [boxMultiset_def] at hΓ₀
    rcases multiset_cons_eq_cons_add_map_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ⟩ | ⟨y, hy, hEq, hΓ⟩
    · rw [← boxMultiset_def] at hΓ; subst hΓ; exact onBox hEq (.cBoxHead hc hnn Γ₀ Γ₂ Δ₀ Δ₂ B₀ p₀)
    · exact mkP (by rw [hΓ, ← boxMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn Γ₀ (Γ + Γ₂.erase A) Δ₀ (Δ + Δ₂) p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← boxMultiset_def] at hΓ; subst hΓ
      exact onBox hEq (.cBoxTail hc hnn (Γ₀.erase y) Γ₂ Δ₀ Δ₂ A₀ B₀ p₀)
  | cDia hc hnn Γ₀ Γ₂ Δ₀ Δ₂ p₀ =>
    rename_i A₀ B₀
    rw [boxMultiset_def] at hΓ₀
    rcases multiset_cons_eq_cons_add_map_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ⟩ | ⟨y, hy, hEq, hΓ⟩
    · rw [← boxMultiset_def] at hΓ; subst hΓ; exact onDia hEq (.cDia hc hnn Γ₀ Γ₂ Δ₀ Δ₂ B₀ p₀)
    · exact mkP (by rw [hΓ, ← boxMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn Γ₀ (Γ + Γ₂.erase A) Δ₀ (Δ + Δ₂) p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← boxMultiset_def] at hΓ; subst hΓ
      exact onBox hEq (.cDia hc hnn (Γ₀.erase y) Γ₂ Δ₀ Δ₂ A₀ B₀ p₀)
  | dualAndC hc hnn Γ₀ Γ₂ _ p₀ =>
    rename_i X Y
    rw [boxMultiset_def] at hΓ₀
    rcases multiset_cons_eq_two_cons_add_map_split hΓ₀ with
      ⟨hEq, hΓ⟩ | ⟨hEq, hΓ⟩ | ⟨_, hΓ⟩ | ⟨z, hz, hEq, hΓ⟩
    · rw [← boxMultiset_def] at hΓ; subst hΓ; exact onBox hEq (.dualAndCHead hc hnn Γ₀ Γ₂ Δ' Y p₀)
    · rw [← boxMultiset_def] at hΓ; subst hΓ; exact onDia hEq (.dualAndC hc hnn Γ₀ Γ₂ Δ' X p₀)
    · exact mkP (by rw [hΓ, ← boxMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        rfl ⟨.dualAndC hc hnn Γ₀ (Γ + Γ₂.erase A) (Δ + Δ') p₀⟩
    · rw [← Multiset.cons_erase hz] at p₀; rw [← boxMultiset_def] at hΓ; subst hΓ
      exact onBox hEq (.dualAndCTail hc hnn (Γ₀.erase z) Γ₂ Δ' X Y p₀)
  | dualOrC hc hnn _ Δ₀ Δ₂ p₀ =>
    exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
      ⟨.dualOrC hc hnn (Γ + Γ') Δ₀ (Δ + Δ₂) p₀⟩
  | kBox hc hn Γ₀ Γ₂ Δ₀ Δ₂ p₀ =>
    rename_i B₀
    rw [boxMultiset_def] at hΓ₀
    rcases multiset_cons_eq_add_map_split hΓ₀ with ⟨_, hΓ⟩ | ⟨y, hy, hEq, hΓ⟩
    · exact mkP (by rw [hΓ, ← boxMultiset_def]; ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.kBox hc hn Γ₀ (Γ + Γ₂.erase A) Δ₀ (Δ + Δ₂) p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← boxMultiset_def] at hΓ; subst hΓ
      exact onBox hEq (.kBox hc hn (Γ₀.erase y) Γ₂ Δ₀ Δ₂ B₀ p₀)
  | kDia hc hn Γ₀ Γ₂ Δ₀ Δ₂ p₀ =>
    rename_i A₀
    rw [boxMultiset_def] at hΓ₀
    rcases multiset_cons_eq_cons_add_map_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ⟩ | ⟨y, hy, hEq, hΓ⟩
    · rw [← boxMultiset_def] at hΓ; subst hΓ; exact onDia hEq (.kDia hc hn Γ₀ Γ₂ Δ₀ Δ₂ p₀)
    · exact mkP (by rw [hΓ, ← boxMultiset_def]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by ac_rfl) ⟨.kDia hc hn Γ₀ (Γ + Γ₂.erase A) Δ₀ (Δ + Δ₂) p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← boxMultiset_def] at hΓ; subst hΓ
      exact onBox hEq (.kDia hc hn (Γ₀.erase y) Γ₂ Δ₀ Δ₂ A₀ p₀)
  | nBox hnc hn _ Δ₂ p₀ =>
    exact mkP rfl (by rw [Multiset.add_cons]) ⟨.nBox hnc hn (Γ + Γ') (Δ + Δ₂) p₀⟩
  | nDia hnc hn Γ₂ _ p₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ, _⟩
    · subst hΓ; exact onDia hEq (.nDia hnc hn Γ' Δ' p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons]) rfl ⟨.nDia hnc hn (Γ + Γ₂.erase A) (Δ + Δ') p₀⟩
  | pBox hp Γ₂ _ p₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ, _⟩
    · subst hΓ; exact onBox hEq (.pBox hp Γ' Δ' p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons]) rfl ⟨.pBox hp (Γ + Γ₂.erase A) (Δ + Δ') p₀⟩
  | pDia hp _ Δ₂ p₀ =>
    exact mkP rfl (by rw [Multiset.add_cons]) ⟨.pDia hp (Γ + Γ') (Δ + Δ₂) p₀⟩
  | dRule hnc hd Γ₂ Δ₂ p₀ =>
    rename_i _ B₀
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ, _⟩
    · subst hΓ; exact onBox hEq (.dRule hnc hd Γ' Δ₂ B₀ p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons]) (by rw [Multiset.add_cons])
        ⟨.dRule hnc hd (Γ + Γ₂.erase A) (Δ + Δ₂) p₀⟩
  | dBox hnc hd Γ₂ _ p₀ =>
    rename_i A₀ B₀
    rcases multiset_cons_eq_two_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨hEq, hΓ⟩ | ⟨_, hΓ⟩
    · subst hΓ; exact onBox hEq (.dBox hnc hd Γ₂ Δ' B₀ p₀)
    · subst hΓ; rw [Multiset.pair_comm] at p₀; exact onBox hEq (.dBox hnc hd Γ₂ Δ' A₀ p₀)
    · exact mkP (by rw [hΓ, Multiset.add_cons, Multiset.add_cons]) rfl
        ⟨.dBox hnc hd (Γ + Γ₂.erase A) (Δ + Δ') p₀⟩
  | dDia hnc hd _ Δ₂ p₀ =>
    exact mkP rfl (by rw [Multiset.add_cons, Multiset.add_cons])
      ⟨.dDia hnc hd (Γ + Γ') (Δ + Δ₂) p₀⟩
  | cdRule hc hd Γ₀ Γ₂ Δ₀ Δ₂ p₀ =>
    rw [boxMultiset_def] at hΓ₀
    rcases multiset_cons_eq_add_map_split hΓ₀ with ⟨_, hΓ⟩ | ⟨y, hy, hEq, hΓ⟩
    · exact mkP (by rw [hΓ, ← boxMultiset_def]; ac_rfl) (by ac_rfl)
        ⟨.cdRule hc hd Γ₀ (Γ + Γ₂.erase A) Δ₀ (Δ + Δ₂) p₀⟩
    · rw [← Multiset.cons_erase hy] at p₀; rw [← boxMultiset_def] at hΓ; subst hΓ
      exact onBox hEq (.cdRule hc hd (Γ₀.erase y) Γ₂ Δ₀ Δ₂ p₀)
  | tBox ht₁ Γ₂ _ p₀ =>
    rename_i X
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨hEq, hΓ⟩ | ⟨_, hΓ, hΓ₂⟩
    · subst hΓ; exact onTBox ht₁ hEq p₀ (Nat.lt_succ_self _)
    · exact mkP (by rw [hΓ]) rfl (prov_tBox_R ht₁ (cutH (Γ₂ := X.box ::ₘ X ::ₘ Γ₂.erase A)
        (Nat.lt_succ_self _) (mkH_L (by
          (conv_rhs => rw [hΓ₂])
          rw [Multiset.cons_swap A X.box, Multiset.cons_swap A X]) p₀ le_rfl)))
  | tDia ht₁ _ _ p₀ => exact prov_tDia_R ht₁ (cutH (Nat.lt_succ_self _) (mkH_L hΓ₀ p₀ le_rfl))

private theorem cut_tBox_left {Γ Γ' Δ Δ' : Multiset (Form Atm)} {C : Form Atm}
    (ht : L.hasT = true)
    (cutC : ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)},
      CSeqProvable L Γ₁ (C ::ₘ Δ₁) → CSeqProvable L (C ::ₘ Γ₂) Δ₂ →
      CSeqProvable L (Γ₁ + Γ₂) (Δ₁ + Δ₂))
    (d₁ : CSeqDeriv L Γ (.box C ::ₘ Δ))
    (cutH : ∀ {m₁ : ℕ} {Γ₁ Δ₁ : Multiset (Form Atm)},
      m₁ < d₁.height → CSeqProvableH L m₁ Γ₁ (.box C ::ₘ Δ₁) →
      CSeqProvable L (Γ₁ + Γ') (Δ₁ + Δ'))
    (hCut1 : CSeqProvable L (C ::ₘ (Γ + Γ')) (Δ + Δ')) :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  refine cut_left_elim d₁ cutH (fun h _ ↦ by cases h) (fun h _ ↦ by cases h)
    (fun h _ _ ↦ by cases h) (fun h _ ↦ by cases h) (fun _ h _ _ ↦ by cases h)
    (fun hEq hp ↦ ?_) (fun h _ ↦ by cases h)
  obtain rfl := box_inj hEq
  match hp with
  | .mBox _ Γ₁ _ A₀ p₀ =>
    have hc : CSeqProvable L (.box A₀ ::ₘ A₀ ::ₘ (Γ₁ + Γ')) (Δ + Δ') :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp) (cutC ⟨p₀⟩ hCut1)
    obtain ⟨q⟩ := hc; exact mkP (by rw [Multiset.cons_add]) rfl ⟨.tBox ht _ _ q⟩
  | .dualOrM _ _ Δ₁ Y p₀ =>
    have hc : CSeqProvable L (Γ + Γ') (.dia Y ::ₘ Y ::ₘ (Δ₁ + Δ')) :=
      mkP (by simp) (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (cutC ⟨p₀⟩ hCut1)
    obtain ⟨q⟩ := hc; exact mkP rfl (by rw [Multiset.cons_add]) ⟨.tDia ht _ _ q⟩
  | .cBox _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀ =>
    have hc1 : CSeqProvable L (.box A₀ ::ₘ A₀ ::ₘ (Γ₀ + (boxMultiset Γ₀ + (Γ₁ + Γ'))))
        (Δ₀ + (diaMultiset Δ₀ + (Δ₁ + Δ'))) :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by ac_rfl) (cutC ⟨p₀⟩ hCut1)
    obtain ⟨q⟩ := hc1
    have htb : CSeqProvable L (boxMultiset Γ₀ + (.box A₀ ::ₘ (Γ₁ + Γ')))
        (Δ₀ + (diaMultiset Δ₀ + (Δ₁ + Δ'))) :=
      prov_tBox_add ht Γ₀
        (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl ⟨.tBox ht _ _ q⟩)
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by ac_rfl)
      (prov_tDia_add ht Δ₀ htb)
  | .dualOrC _ _ _ Δ₀ Δ₁ Y p₀ =>
    have hc1 : CSeqProvable L (Γ + Γ')
        (.dia Y ::ₘ Y ::ₘ (Δ₀ + (diaMultiset Δ₀ + (Δ₁ + Δ')))) :=
      mkP (by simp) (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (cutC ⟨p₀⟩ hCut1)
    obtain ⟨q⟩ := hc1
    have htd : CSeqProvable L (Γ + Γ') (diaMultiset Δ₀ + (.dia Y ::ₘ (Δ₁ + Δ'))) :=
      prov_tDia_add ht Δ₀
        (mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) ⟨.tDia ht _ _ q⟩)
    exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) htd
  | .kBox _ _ Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    have hc1 : CSeqProvable L (Γ₀ + (boxMultiset Γ₀ + (Γ₁ + Γ')))
        (Δ₀ + (diaMultiset Δ₀ + (Δ₁ + Δ'))) :=
      mkP (by ac_rfl) (by ac_rfl) (cutC ⟨p₀⟩ hCut1)
    exact mkP (by ac_rfl) (by ac_rfl) (prov_tDia_add ht Δ₀ (prov_tBox_add ht Γ₀ hc1))
  | .nBox _ _ _ _ p₀ => simpa using cutC ⟨p₀⟩ hCut1

private theorem cut_tDia_right {Γ Γ' Δ Δ' : Multiset (Form Atm)} {C : Form Atm}
    (ht : L.hasT = true)
    (cutC : ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)},
      CSeqProvable L Γ₁ (C ::ₘ Δ₁) → CSeqProvable L (C ::ₘ Γ₂) Δ₂ →
      CSeqProvable L (Γ₁ + Γ₂) (Δ₁ + Δ₂))
    (d₂ : CSeqDeriv L (.dia C ::ₘ Γ') Δ')
    (cutH : ∀ {m₂ : ℕ} {Γ₂ Δ₂ : Multiset (Form Atm)},
      m₂ < d₂.height → CSeqProvableH L m₂ (.dia C ::ₘ Γ₂) Δ₂ →
      CSeqProvable L (Γ + Γ₂) (Δ + Δ₂))
    (hCut1 : CSeqProvable L (Γ + Γ') (C ::ₘ (Δ + Δ'))) :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  refine cut_right_elim (Or.inr ⟨C, rfl⟩) d₂ cutH (fun _ h _ _ ↦ by cases h)
    (fun h _ ↦ by cases h) (fun hEq hp ↦ ?_)
  obtain rfl := dia_inj hEq
  match hp with
  | .mDia _ _ Δ₂ B₀ p₀ =>
    have hc : CSeqProvable L (Γ + Γ') (.dia B₀ ::ₘ B₀ ::ₘ (Δ + Δ₂)) :=
      mkP (by simp) (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (cutC hCut1 ⟨p₀⟩)
    obtain ⟨q⟩ := hc; exact mkP rfl (by rw [Multiset.add_cons]) ⟨.tDia ht _ _ q⟩
  | .dualAndM _ Γ₂ _ X p₀ =>
    have p₀' : CSeqDeriv L (C ::ₘ {X}) 0 := by
      rw [Multiset.pair_comm, Multiset.insert_eq_cons] at p₀; exact p₀
    have hc : CSeqProvable L (.box X ::ₘ X ::ₘ (Γ + Γ₂)) (Δ + Δ') :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp) (cutC hCut1 ⟨p₀'⟩)
    obtain ⟨q⟩ := hc; exact mkP (by rw [Multiset.add_cons]) rfl ⟨.tBox ht _ _ q⟩
  | .cDia _ _ Γ₀ Γ₂ Δ₀ Δ₂ B₀ p₀ =>
    have hc1 : CSeqProvable L (Γ₀ + (boxMultiset Γ₀ + (Γ + Γ₂)))
        (.dia B₀ ::ₘ B₀ ::ₘ (Δ₀ + (diaMultiset Δ₀ + (Δ + Δ₂)))) :=
      mkP (by ac_rfl) (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (cutC hCut1 ⟨p₀⟩)
    obtain ⟨q⟩ := hc1
    have htd : CSeqProvable L (Γ₀ + (boxMultiset Γ₀ + (Γ + Γ₂)))
        (diaMultiset Δ₀ + (.dia B₀ ::ₘ (Δ + Δ₂))) :=
      prov_tDia_add ht Δ₀
        (mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl) ⟨.tDia ht _ _ q⟩)
    exact mkP (by ac_rfl) (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
      (prov_tBox_add ht Γ₀ htd)
  | .dualAndC _ _ Γ₀ Γ₂ _ X p₀ =>
    have p₀' : CSeqDeriv L (C ::ₘ X ::ₘ Γ₀) 0 := by rw [Multiset.cons_swap]; exact p₀
    have hc1 : CSeqProvable L (.box X ::ₘ X ::ₘ (Γ₀ + (boxMultiset Γ₀ + (Γ + Γ₂)))) (Δ + Δ') :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp) (cutC hCut1 ⟨p₀'⟩)
    obtain ⟨q⟩ := hc1
    have htb : CSeqProvable L (boxMultiset Γ₀ + (.box X ::ₘ (Γ + Γ₂))) (Δ + Δ') :=
      prov_tBox_add ht Γ₀
        (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl ⟨.tBox ht _ _ q⟩)
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl htb
  | .kDia _ _ Γ₀ Γ₂ Δ₀ Δ₂ p₀ =>
    have hc1 : CSeqProvable L (Γ₀ + (boxMultiset Γ₀ + (Γ + Γ₂)))
        (Δ₀ + (diaMultiset Δ₀ + (Δ + Δ₂))) :=
      mkP (by ac_rfl) (by ac_rfl) (cutC hCut1 ⟨p₀⟩)
    exact mkP (by ac_rfl) (by ac_rfl) (prov_tBox_add ht Γ₀ (prov_tDia_add ht Δ₀ hc1))
  | .nDia _ _ _ _ p₀ => simpa using cutC hCut1 ⟨p₀⟩

private theorem cut_box_pp {Γ Γ' Δ Δ' : Multiset (Form Atm)} {C : Form Atm}
    (cutC : ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)},
      CSeqProvable L Γ₁ (C ::ₘ Δ₁) → CSeqProvable L (C ::ₘ Γ₂) Δ₂ →
      CSeqProvable L (Γ₁ + Γ₂) (Δ₁ + Δ₂))
    (hpL : BoxLeftPrem L C Γ Δ) (hpR : BoxRightPrem L C Γ' Δ') :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  match hpL with
  | .mBox hnc Γ₁ Δ₁ A₀ p₀ =>
    match hpR with
    | .mBox _ _ Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [Multiset.cons_add]) (by rw [Multiset.add_cons])
        ⟨.mBox hnc (Γ₁ + Γ') (Δ₁ + Δ₂) q⟩
    | .dualAndM _ Γ₂ _ Y q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp)
        ⟨.dualAndM hnc (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
    | .pBox hp _ _ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [Multiset.cons_add]) (by simp) ⟨.pBox hp (Γ₁ + Γ') (Δ₁ + Δ') q⟩
    | .dRule _ hd _ Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [Multiset.cons_add]) (by rw [Multiset.add_cons])
        ⟨.dRule hnc hd (Γ₁ + Γ') (Δ₁ + Δ₂) q⟩
    | .dBox _ hd Γ₂ _ X q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp)
        ⟨.dBox hnc hd (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
    | .cBoxHead hc .. | .cBoxTail hc .. | .cDia hc .. | .dualAndCHead hc .. | .dualAndCTail hc ..
    | .kBox hc .. | .kDia hc .. | .cdRule hc .. => exact absurd hc (by rw [hnc]; decide)
  | .dualOrM hnc Γ₁ Δ₁ Y p₀ =>
    match hpR with
    | .mBox _ _ Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.add_comm, Multiset.singleton_add,
        ← Multiset.insert_eq_cons] at q
      exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.dualOrM hnc (Γ₁ + Γ') (Δ₁ + Δ₂) q⟩
    | .dualAndM _ Γ₂ _ X q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl) ⟨.mDia hnc (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
    | .pBox hp _ _ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP rfl (by rw [Multiset.cons_add]) ⟨.pDia hp (Γ₁ + Γ') (Δ₁ + Δ') q⟩
    | .dRule _ hd _ Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.singleton_add, ← Multiset.insert_eq_cons] at q
      exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.dDia hnc hd (Γ₁ + Γ') (Δ₁ + Δ₂) q⟩
    | .dBox _ hd Γ₂ _ X q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by rw [Multiset.add_cons]) (by rw [Multiset.cons_add])
        ⟨.dRule hnc hd (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
    | .cBoxHead hc .. | .cBoxTail hc .. | .cDia hc .. | .dualAndCHead hc .. | .dualAndCTail hc ..
    | .kBox hc .. | .kDia hc .. | .cdRule hc .. => exact absurd hc (by rw [hnc]; decide)
  | .nBox hnc hn _ _ p₀ =>
    match hpR with
    | .mBox _ _ Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.zero_add] at q
      exact mkP rfl (by rw [Multiset.add_cons]) ⟨.nBox hnc hn (Γ + Γ') (Δ + Δ₂) q⟩
    | .dualAndM _ Γ₂ _ Y q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.zero_add] at q
      exact mkP (by rw [Multiset.add_cons]) rfl ⟨.nDia hnc hn (Γ + Γ₂) (Δ + Δ') q⟩
    | .pBox _ _ _ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact False.elim (not_cSeqDeriv_empty (by simp) (by simp) q)
    | .dRule _ hd _ Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.zero_add] at q
      exact mkP rfl (by rw [Multiset.add_cons])
        ⟨.pDia (hasRuleP_of_not_hasC_hasD hnc hd) (Γ + Γ') (Δ + Δ₂) q⟩
    | .dBox _ hd Γ₂ _ X q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.zero_add] at q
      exact mkP (by rw [Multiset.add_cons]) rfl
        ⟨.pBox (hasRuleP_of_not_hasC_hasD hnc hd) (Γ + Γ₂) (Δ + Δ') q⟩
    | .cBoxHead hc .. | .cBoxTail hc .. | .cDia hc .. | .dualAndCHead hc .. | .dualAndCTail hc ..
    | .kBox hc .. | .kDia hc .. | .cdRule hc .. => exact absurd hc (by rw [hnc]; decide)
  | .cBox hc hnn Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀ =>
    match hpR with
    | .mBox hnc .. | .dualAndM hnc .. | .dRule hnc .. | .dBox hnc .. =>
      exact absurd hc (by rw [hnc]; decide)
    | .pBox hp .. => exact absurd hc (by rw [not_hasC_of_hasRuleP hp]; decide)
    | .kBox _ hn .. | .kDia _ hn .. => exact absurd hnn (by rw [hn]; decide)
    | .cBoxHead _ _ Γ₀' Γ₂ Δ₀' Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.cons_add, Multiset.add_cons] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
        ⟨.cBox hc hnn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .cBoxTail _ _ Γ₀' Γ₂ Δ₀' Δ₂ A₀' B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap]) rfl ⟨q₀⟩)
      rw [Multiset.add_cons, Multiset.add_cons] at q
      exact mkP (by
          rw [boxMultiset_add, boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
        ⟨.cBox hc hnn (A₀ ::ₘ Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .cDia _ _ Γ₀' Γ₂ Δ₀' Δ₂ A₀' B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap]) rfl ⟨q₀⟩)
      rw [Multiset.add_cons, Multiset.add_cons] at q
      exact mkP (by
          rw [boxMultiset_add, boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
        ⟨.cDia hc hnn (A₀ ::ₘ Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .dualAndCHead _ _ Γ₀' Γ₂ _ Y q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rcases multiset_eq_zero_or_cons Δ₀ with rfl | ⟨Z, Δ₀', rfl⟩
      · rw [Multiset.cons_add, Multiset.add_cons, Multiset.zero_add] at q
        exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl)
          (by simp) ⟨.dualAndC hc hnn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
      · rw [Multiset.add_cons, Multiset.cons_add, Multiset.add_zero] at q
        exact mkP (by
            rw [boxMultiset_cons, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by rw [diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.cDia hc hnn (A₀ ::ₘ (Γ₀ + Γ₀')) (Γ₁ + Γ₂) Δ₀' (Δ₁ + Δ') q⟩
    | .dualAndCTail _ _ Γ₀' Γ₂ _ X Y q₀ =>
      obtain ⟨q⟩ :=
        cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap C X, Multiset.cons_swap C Y]) rfl ⟨q₀⟩)
      rcases multiset_eq_zero_or_cons Δ₀ with rfl | ⟨Z, Δ₀', rfl⟩
      · rw [Multiset.add_cons, Multiset.add_cons, Multiset.zero_add] at q
        exact mkP (by
            rw [boxMultiset_add, boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by simp) ⟨.dualAndC hc hnn (A₀ ::ₘ Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
      · rw [Multiset.add_cons, Multiset.add_cons, Multiset.cons_swap X Y, Multiset.add_zero] at q
        exact mkP (by
            rw [boxMultiset_cons, boxMultiset_add, boxMultiset_cons]
            (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by rw [diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.cDia hc hnn (X ::ₘ (A₀ ::ₘ Γ₀ + Γ₀')) (Γ₁ + Γ₂) Δ₀' (Δ₁ + Δ') q⟩
    | .cdRule _ hd Γ₀' Γ₂ Δ₀' Δ₂ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by
          rw [boxMultiset_add, boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by rw [diaMultiset_add]; ac_rfl)
        ⟨.cdRule hc hd (A₀ ::ₘ Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
  | .dualOrC hc hnn Γ₁ Δ₀ Δ₁ Y p₀ =>
    match hpR with
    | .mBox hnc .. | .dualAndM hnc .. | .dRule hnc .. | .dBox hnc .. =>
      exact absurd hc (by rw [hnc]; decide)
    | .pBox hp .. => exact absurd hc (by rw [not_hasC_of_hasRuleP hp]; decide)
    | .kBox _ hn .. | .kDia _ hn .. => exact absurd hnn (by rw [hn]; decide)
    | .cBoxHead _ _ Γ₀' Γ₂ Δ₀' Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap Y B₀] at q
      rcases multiset_eq_zero_or_cons Γ₀' with rfl | ⟨Z, Γ₀'', rfl⟩
      · exact mkP (by simp)
          (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
          ⟨.dualOrC hc hnn (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
      · exact mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by
            rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.cBox hc hnn Γ₀'' (Γ₁ + Γ₂) (Y ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
    | .cBoxTail _ _ Γ₀' Γ₂ Δ₀' Δ₂ A₀' B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap]) rfl ⟨q₀⟩)
      rw [Multiset.zero_add, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap Y B₀] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by
          rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn Γ₀' (Γ₁ + Γ₂) (Y ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
    | .cDia _ _ Γ₀' Γ₂ Δ₀' Δ₂ A₀' B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap]) rfl ⟨q₀⟩)
      rw [Multiset.zero_add, Multiset.cons_add, Multiset.add_cons] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by
          rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn Γ₀' (Γ₁ + Γ₂) (B₀ ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
    | .dualAndCHead _ _ Γ₀' Γ₂ _ X q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn Γ₀' (Γ₁ + Γ₂) Δ₀ (Δ₁ + Δ') q⟩
    | .dualAndCTail _ _ Γ₀' Γ₂ _ X Z q₀ =>
      obtain ⟨q⟩ :=
        cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap C X, Multiset.cons_swap C Z]) rfl ⟨q₀⟩)
      rw [Multiset.zero_add, Multiset.add_zero, Multiset.cons_swap X Z] at q
      exact mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn (X ::ₘ Γ₀') (Γ₁ + Γ₂) Δ₀ (Δ₁ + Δ') q⟩
    | .cdRule _ hd Γ₀' Γ₂ Δ₀' Δ₂ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.cons_add] at q
      exact mkP (by ac_rfl) (by
          rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cdRule hc hd Γ₀' (Γ₁ + Γ₂) (Y ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
  | .kBox hc hn Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
    match hpR with
    | .mBox hnc .. | .dualAndM hnc .. | .dRule hnc .. | .dBox hnc .. =>
      exact absurd hc (by rw [hnc]; decide)
    | .pBox hp .. => exact absurd hc (by rw [not_hasC_of_hasRuleP hp]; decide)
    | .cBoxHead _ hnn .. | .cBoxTail _ hnn .. | .cDia _ hnn .. | .dualAndCHead _ hnn ..
    | .dualAndCTail _ hnn .. => exact absurd hn (by rw [hnn]; decide)
    | .kBox _ _ Γ₀' Γ₂ Δ₀' Δ₂ B₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.add_cons] at q
      exact mkP (by rw [boxMultiset_add]; ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
        ⟨.kBox hc hn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .kDia _ _ Γ₀' Γ₂ Δ₀' Δ₂ A₀ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ (mkP (by rw [Multiset.cons_swap]) rfl ⟨q₀⟩)
      rw [Multiset.add_cons] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl)
        (by rw [diaMultiset_add]; ac_rfl)
        ⟨.kDia hc hn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .cdRule _ hd Γ₀' Γ₂ Δ₀' Δ₂ q₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [boxMultiset_add]; ac_rfl) (by rw [diaMultiset_add]; ac_rfl)
        ⟨.cdRule hc hd (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩

private theorem cut_dia_pp {Γ Γ' Δ Δ' : Multiset (Form Atm)} {C : Form Atm}
    (cutC : ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)},
      CSeqProvable L Γ₁ (C ::ₘ Δ₁) → CSeqProvable L (C ::ₘ Γ₂) Δ₂ →
      CSeqProvable L (Γ₁ + Γ₂) (Δ₁ + Δ₂))
    (hpL : DiaLeftPrem L C Γ Δ) (hpR : DiaRightPrem L C Γ' Δ') :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  match hpR with
  | .mDia hnc Γ₂ Δ₂ B₀ q₀ =>
    match hpL with
    | .mDia _ Γ₁ _ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [Multiset.cons_add]) (by rw [Multiset.add_cons])
        ⟨.mDia hnc (Γ₁ + Γ₂) (Δ + Δ₂) q⟩
    | .dualOrM _ _ Δ₁ X p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.singleton_add, ← Multiset.insert_eq_cons] at q
      exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.dualOrM hnc (Γ + Γ₂) (Δ₁ + Δ₂) q⟩
    | .pDia hp _ _ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.zero_add] at q
      exact mkP rfl (by rw [Multiset.add_cons]) ⟨.pDia hp (Γ + Γ₂) (Δ + Δ₂) q⟩
    | .dRule _ hd Γ₁ _ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [Multiset.cons_add]) (by rw [Multiset.add_cons])
        ⟨.dRule hnc hd (Γ₁ + Γ₂) (Δ + Δ₂) q⟩
    | .dDia _ hd _ Δ₁ Y p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.singleton_add, ← Multiset.insert_eq_cons] at q
      exact mkP rfl (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.dDia hnc hd (Γ + Γ₂) (Δ₁ + Δ₂) q⟩
    | .cDiaHead hc .. | .cDiaTail hc .. | .cBox hc .. | .dualOrCHead hc .. | .dualOrCTail hc ..
    | .kDia hc .. | .kBox hc .. | .cdRule hc .. => exact absurd hc (by rw [hnc]; decide)
  | .dualAndM hnc Γ₂ _ X q₀ =>
    have q₀' : CSeqDeriv L (C ::ₘ {X}) 0 := by
      rw [Multiset.pair_comm, Multiset.insert_eq_cons] at q₀; exact q₀
    match hpL with
    | .mDia _ Γ₁ _ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩
      rw [Multiset.add_comm, Multiset.singleton_add, ← Multiset.insert_eq_cons,
        Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp)
        ⟨.dualAndM hnc (Γ₁ + Γ₂) (Δ + Δ') q⟩
    | .dualOrM _ _ Δ₁ Z p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl) ⟨.mBox hnc (Γ + Γ₂) (Δ₁ + Δ') q⟩
    | .pDia hp _ _ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by rw [Multiset.add_cons]) (by simp) ⟨.pBox hp (Γ + Γ₂) (Δ + Δ') q⟩
    | .dRule _ hd Γ₁ _ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩
      rw [Multiset.singleton_add, ← Multiset.insert_eq_cons, Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) (by simp)
        ⟨.dBox hnc hd (Γ₁ + Γ₂) (Δ + Δ') q⟩
    | .dDia _ hd _ Δ₁ Y p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by rw [Multiset.add_cons]) (by rw [Multiset.cons_add])
        ⟨.dRule hnc hd (Γ + Γ₂) (Δ₁ + Δ') q⟩
    | .cDiaHead hc .. | .cDiaTail hc .. | .cBox hc .. | .dualOrCHead hc .. | .dualOrCTail hc ..
    | .kDia hc .. | .kBox hc .. | .cdRule hc .. => exact absurd hc (by rw [hnc]; decide)
  | .nDia hnc hn _ _ q₀ =>
    match hpL with
    | .mDia _ Γ₁ _ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.add_zero, Multiset.add_zero] at q
      exact mkP (by rw [Multiset.cons_add]) rfl ⟨.nDia hnc hn (Γ₁ + Γ') (Δ + Δ') q⟩
    | .dualOrM _ _ Δ₁ X p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP rfl (by rw [Multiset.cons_add]) ⟨.nBox hnc hn (Γ + Γ') (Δ₁ + Δ') q⟩
    | .pDia _ _ _ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact False.elim (not_cSeqDeriv_empty (by simp) (by simp) q)
    | .dRule _ hd Γ₁ _ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.add_zero, Multiset.add_zero] at q
      exact mkP (by rw [Multiset.cons_add]) rfl
        ⟨.pBox (hasRuleP_of_not_hasC_hasD hnc hd) (Γ₁ + Γ') (Δ + Δ') q⟩
    | .dDia _ hd _ Δ₁ Y p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP rfl (by rw [Multiset.cons_add])
        ⟨.pDia (hasRuleP_of_not_hasC_hasD hnc hd) (Γ + Γ') (Δ₁ + Δ') q⟩
    | .cDiaHead hc .. | .cDiaTail hc .. | .cBox hc .. | .dualOrCHead hc .. | .dualOrCTail hc ..
    | .kDia hc .. | .kBox hc .. | .cdRule hc .. => exact absurd hc (by rw [hnc]; decide)
  | .cDia hc hnn Γ₀' Γ₂ Δ₀' Δ₂ B₀ q₀ =>
    match hpL with
    | .mDia hnc .. | .dualOrM hnc .. | .dRule hnc .. | .dDia hnc .. =>
      exact absurd hc (by rw [hnc]; decide)
    | .pDia hp .. => exact absurd hc (by rw [not_hasC_of_hasRuleP hp]; decide)
    | .kDia _ hn .. | .kBox _ hn .. => exact absurd hnn (by rw [hn]; decide)
    | .cDiaHead _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.cons_add, Multiset.add_cons] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
        ⟨.cDia hc hnn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .cDiaTail _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ B₀' p₀ =>
      obtain ⟨q⟩ := cutC (mkP rfl (by rw [Multiset.cons_swap]) ⟨p₀⟩) ⟨q₀⟩
      rw [Multiset.cons_add, Multiset.add_cons] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl) (by
          rw [diaMultiset_add, diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (B₀' ::ₘ Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .cBox _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ B₀' p₀ =>
      obtain ⟨q⟩ := cutC (mkP rfl (by rw [Multiset.cons_swap]) ⟨p₀⟩) ⟨q₀⟩
      rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_cons] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl) (by
          rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (B₀ ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
    | .dualOrCHead _ _ Γ₁ Δ₀ Δ₁ X p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.cons_add, Multiset.add_cons] at q
      rcases multiset_eq_zero_or_cons Γ₀' with rfl | ⟨Z, Γ₀'', rfl⟩
      · exact mkP (by simp)
          (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
          ⟨.dualOrC hc hnn (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
      · exact mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by
            rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.cBox hc hnn Γ₀'' (Γ₁ + Γ₂) (B₀ ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
    | .dualOrCTail _ _ Γ₁ Δ₀ Δ₁ X Y p₀ =>
      obtain ⟨q⟩ :=
        cutC (mkP rfl (by rw [Multiset.cons_swap C X, Multiset.cons_swap C Y]) ⟨p₀⟩) ⟨q₀⟩
      rw [Multiset.zero_add, Multiset.cons_add, Multiset.cons_add, Multiset.add_cons] at q
      rcases multiset_eq_zero_or_cons Γ₀' with rfl | ⟨Z, Γ₀'', rfl⟩
      · exact mkP (by simp) (by
            rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.dualOrC hc hnn (Γ₁ + Γ₂) (B₀ ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
      · exact mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by
            rw [diaMultiset_cons, diaMultiset_cons, diaMultiset_add]
            (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.cBox hc hnn Γ₀'' (Γ₁ + Γ₂) (Y ::ₘ B₀ ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
    | .cdRule _ hd Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.add_cons] at q
      exact mkP (by rw [boxMultiset_add]; ac_rfl) (by
          rw [diaMultiset_cons, diaMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cdRule hc hd (Γ₀ + Γ₀') (Γ₁ + Γ₂) (B₀ ::ₘ (Δ₀ + Δ₀')) (Δ₁ + Δ₂) q⟩
  | .dualAndC hc hnn Γ₀' Γ₂ _ X q₀ =>
    have q₀' : CSeqDeriv L (C ::ₘ X ::ₘ Γ₀') 0 := by rw [Multiset.cons_swap]; exact q₀
    match hpL with
    | .mDia hnc .. | .dualOrM hnc .. | .dRule hnc .. | .dDia hnc .. =>
      exact absurd hc (by rw [hnc]; decide)
    | .pDia hp .. => exact absurd hc (by rw [not_hasC_of_hasRuleP hp]; decide)
    | .kDia _ hn .. | .kBox _ hn .. => exact absurd hnn (by rw [hn]; decide)
    | .cDiaHead _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩
      rcases multiset_eq_zero_or_cons Δ₀ with rfl | ⟨Z, Δ₀', rfl⟩
      · rw [Multiset.add_cons, Multiset.cons_add, Multiset.zero_add] at q
        exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl)
          (by simp) ⟨.dualAndC hc hnn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₁ + Δ') q⟩
      · rw [Multiset.cons_add, Multiset.add_cons, Multiset.add_zero] at q
        exact mkP (by
            rw [boxMultiset_cons, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          (by rw [diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
          ⟨.cDia hc hnn (X ::ₘ (Γ₀ + Γ₀')) (Γ₁ + Γ₂) Δ₀' (Δ₁ + Δ') q⟩
    | .cDiaTail _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ B₀ p₀ =>
      obtain ⟨q⟩ := cutC (mkP rfl (by rw [Multiset.cons_swap]) ⟨p₀⟩) ⟨q₀'⟩
      rw [Multiset.cons_add, Multiset.add_cons, Multiset.add_zero] at q
      exact mkP (by
          rw [boxMultiset_cons, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cDia hc hnn (X ::ₘ (Γ₀ + Γ₀')) (Γ₁ + Γ₂) Δ₀ (Δ₁ + Δ') q⟩
    | .cBox _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ B₀ p₀ =>
      obtain ⟨q⟩ := cutC (mkP rfl (by rw [Multiset.cons_swap]) ⟨p₀⟩) ⟨q₀'⟩
      rw [Multiset.cons_add, Multiset.add_cons, Multiset.add_zero] at q
      exact mkP (by
          rw [boxMultiset_cons, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn (X ::ₘ (Γ₀ + Γ₀')) (Γ₁ + Γ₂) Δ₀ (Δ₁ + Δ') q⟩
    | .dualOrCHead _ _ Γ₁ Δ₀ Δ₁ X' p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩; rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn Γ₀' (Γ₁ + Γ₂) Δ₀ (Δ₁ + Δ') q⟩
    | .dualOrCTail _ _ Γ₁ Δ₀ Δ₁ X' Y p₀ =>
      obtain ⟨q⟩ :=
        cutC (mkP rfl (by rw [Multiset.cons_swap C X', Multiset.cons_swap C Y]) ⟨p₀⟩) ⟨q₀'⟩
      rw [Multiset.zero_add, Multiset.add_zero] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by rw [diaMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        ⟨.cBox hc hnn Γ₀' (Γ₁ + Γ₂) (Y ::ₘ Δ₀) (Δ₁ + Δ') q⟩
    | .cdRule _ hd Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀'⟩; rw [Multiset.add_cons, Multiset.add_zero] at q
      exact mkP (by
          rw [boxMultiset_cons, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        (by ac_rfl) ⟨.cdRule hc hd (X ::ₘ (Γ₀ + Γ₀')) (Γ₁ + Γ₂) Δ₀ (Δ₁ + Δ') q⟩
  | .kDia hc hn Γ₀' Γ₂ Δ₀' Δ₂ q₀ =>
    match hpL with
    | .mDia hnc .. | .dualOrM hnc .. | .dRule hnc .. | .dDia hnc .. =>
      exact absurd hc (by rw [hnc]; decide)
    | .pDia hp .. => exact absurd hc (by rw [not_hasC_of_hasRuleP hp]; decide)
    | .cDiaHead _ hnn .. | .cDiaTail _ hnn .. | .cBox _ hnn .. | .dualOrCHead _ hnn ..
    | .dualOrCTail _ hnn .. => exact absurd hn (by rw [hnn]; decide)
    | .kDia _ _ Γ₀ Γ₁ Δ₀ Δ₁ A₀ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩; rw [Multiset.cons_add] at q
      exact mkP (by (repeat rw [← Multiset.singleton_add]); rw [boxMultiset_add]; ac_rfl)
        (by rw [diaMultiset_add]; ac_rfl)
        ⟨.kDia hc hn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .kBox _ _ Γ₀ Γ₁ Δ₀ Δ₁ B₀ p₀ =>
      obtain ⟨q⟩ := cutC (mkP rfl (by rw [Multiset.cons_swap]) ⟨p₀⟩) ⟨q₀⟩
      rw [Multiset.cons_add] at q
      exact mkP (by rw [boxMultiset_add]; ac_rfl)
        (by (repeat rw [← Multiset.singleton_add]); rw [diaMultiset_add]; ac_rfl)
        ⟨.kBox hc hn (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩
    | .cdRule _ hd Γ₀ Γ₁ Δ₀ Δ₁ p₀ =>
      obtain ⟨q⟩ := cutC ⟨p₀⟩ ⟨q₀⟩
      exact mkP (by rw [boxMultiset_add]; ac_rfl) (by rw [diaMultiset_add]; ac_rfl)
        ⟨.cdRule hc hd (Γ₀ + Γ₀') (Γ₁ + Γ₂) (Δ₀ + Δ₀') (Δ₁ + Δ₂) q⟩

private theorem cut_aux_bound :
    ∀ (c hsum : ℕ) {Γ Γ' Δ Δ' : Multiset (Form Atm)} (A : Form Atm),
      A.complexity ≤ c →
      ∀ (d₁ : CSeqDeriv L Γ (A ::ₘ Δ)) (d₂ : CSeqDeriv L (A ::ₘ Γ') Δ'),
        d₁.height + d₂.height ≤ hsum →
        CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ihC =>
    intro hsum
    induction hsum using Nat.strong_induction_on with
    | ind hsum ihH =>
      intro Γ Γ' Δ Δ' A hAc d₁ d₂ hs
      have cutC : ∀ {B : Form Atm}, B.complexity < A.complexity →
          ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)},
            CSeqProvable L Γ₁ (B ::ₘ Δ₁) → CSeqProvable L (B ::ₘ Γ₂) Δ₂ →
            CSeqProvable L (Γ₁ + Γ₂) (Δ₁ + Δ₂) := by
        intro B hB Γ₁ Γ₂ Δ₁ Δ₂ ⟨p₁⟩ ⟨p₂⟩
        exact ihC B.complexity (lt_of_lt_of_le hB hAc) (p₁.height + p₂.height) B le_rfl p₁ p₂
          le_rfl
      have cutH₁ : ∀ {m₁ : ℕ} {Γ₁ Δ₁ : Multiset (Form Atm)},
          m₁ < d₁.height → CSeqProvableH L m₁ Γ₁ (A ::ₘ Δ₁) →
          CSeqProvable L (Γ₁ + Γ') (Δ₁ + Δ') := by
        intro m₁ Γ₁ Δ₁ hm₁ ⟨p₁, hp₁⟩
        exact ihH (m₁ + d₂.height) (lt_of_lt_of_le (Nat.add_lt_add_right hm₁ _) hs)
          A hAc p₁ d₂ (Nat.add_le_add_right hp₁ _)
      have cutH₂ : ∀ {m₂ : ℕ} {Γ₂ Δ₂ : Multiset (Form Atm)},
          m₂ < d₂.height → CSeqProvableH L m₂ (A ::ₘ Γ₂) Δ₂ →
          CSeqProvable L (Γ + Γ₂) (Δ + Δ₂) := by
        intro m₂ Γ₂ Δ₂ hm₂ ⟨p₂, hp₂⟩
        exact ihH (d₁.height + m₂) (lt_of_lt_of_le (Nat.add_lt_add_left hm₂ _) hs)
          A hAc d₁ p₂ (Nat.add_le_add_left hp₂ _)
      by_cases hBox : ∃ C, A = .box C
      · obtain ⟨C, rfl⟩ := hBox
        refine cut_right_elim (Or.inl ⟨C, rfl⟩) d₂ cutH₂ (fun ht hEq d₀ hd₀ ↦ ?_)
          (fun hEq hpR ↦ ?_) (fun h _ ↦ by cases h)
        · obtain rfl := box_inj hEq
          have hCut1 : CSeqProvable L (C ::ₘ (Γ + Γ')) (Δ + Δ') :=
            mkP (by rw [Multiset.add_cons]) rfl (cutH₂ hd₀ ⟨d₀, le_rfl⟩)
          exact cut_tBox_left ht (cutC (by simp)) d₁ cutH₁ hCut1
        · obtain rfl := box_inj hEq
          refine cut_left_elim d₁ cutH₁ (fun h _ ↦ by cases h) (fun h _ ↦ by cases h)
            (fun h _ _ ↦ by cases h) (fun h _ ↦ by cases h) (fun _ h _ _ ↦ by cases h)
            (fun hEq' hpL ↦ ?_) (fun h _ ↦ by cases h)
          obtain rfl := box_inj hEq'
          exact cut_box_pp (cutC (by simp)) hpL hpR
      · refine cut_left_elim d₁ cutH₁ ?_ ?_ ?_ ?_ ?_ (fun h _ ↦ False.elim (hBox ⟨_, h⟩)) ?_
        · intro Γ₁ p hEq hΓ
          subst hEq; rw [hΓ]
          exact mkP (by rw [Multiset.cons_add, Multiset.add_cons]) rfl
            (prov_wkL_add Γ₁ (prov_wkR_add Δ ⟨d₂⟩))
        · intro X Y hEq p₀
          subst hEq
          obtain ⟨⟨q₁, _⟩, ⟨q₂, _⟩⟩ := hp_inv_impL ⟨d₂, le_rfl⟩
          have h1 := cutC (B := X) (by simp; omega) ⟨q₁⟩ ⟨p₀⟩
          have h1' : CSeqProvable L (Γ + Γ') (Y ::ₘ (Δ + Δ')) :=
            mkP (Multiset.add_comm Γ Γ') (by rw [Multiset.add_cons, Multiset.add_comm Δ Δ']) h1
          have h2 := cutC (B := Y) (by simp; omega) h1' ⟨q₂⟩
          exact mkP (Multiset.add_comm Γ Γ') (Multiset.add_comm Δ Δ')
            (prov_ctrL_add Γ' (prov_ctrR_add Δ' (mkP (by ac_rfl) (by ac_rfl) h2)))
        · intro X Y hEq p₁ p₂
          subst hEq
          obtain ⟨q₀, _⟩ := hp_inv_andL ⟨d₂, le_rfl⟩
          have h1 := cutC (B := X) (by simp; omega) ⟨p₁⟩ ⟨q₀⟩
          have h1' : CSeqProvable L (Y ::ₘ (Γ + Γ')) (Δ + Δ') :=
            mkP (by rw [← Multiset.add_cons]) rfl h1
          have h2 := cutC (B := Y) (by simp; omega) ⟨p₂⟩ h1'
          exact prov_ctrL_add Γ (prov_ctrR_add Δ (mkP (by ac_rfl) (by ac_rfl) h2))
        · intro X Y hEq p₀
          subst hEq
          obtain ⟨⟨q₁, _⟩, ⟨q₂, _⟩⟩ := hp_inv_orL ⟨d₂, le_rfl⟩
          have h1 := cutC (B := X) (by simp; omega) ⟨p₀⟩ ⟨q₁⟩
          have h1' : CSeqProvable L (Γ + Γ') (Y ::ₘ (Δ + Δ')) :=
            mkP rfl (by rw [← Multiset.cons_add]) h1
          have h2 := cutC (B := Y) (by simp; omega) h1' ⟨q₂⟩
          exact mkP (Multiset.add_comm Γ Γ') (Multiset.add_comm Δ Δ')
            (prov_ctrL_add Γ' (prov_ctrR_add Δ' (mkP (by ac_rfl) (by ac_rfl) h2)))
        · intro C ht hEq d₀ hd₀
          subst hEq
          have hCut1 : CSeqProvable L (Γ + Γ') (C ::ₘ (Δ + Δ')) :=
            mkP rfl (Multiset.cons_add C Δ Δ').symm (cutH₁ hd₀ ⟨d₀, le_rfl⟩)
          exact cut_tDia_right ht (cutC (by simp)) d₂ cutH₂ hCut1
        · intro C hEq hpL
          subst hEq
          refine cut_right_elim (Or.inr ⟨C, rfl⟩) d₂ cutH₂ (fun _ h _ _ ↦ by cases h)
            (fun h _ ↦ by cases h) (fun hEq' hpR ↦ ?_)
          obtain rfl := dia_inj hEq'
          exact cut_dia_pp (cutC (by simp)) hpL hpR

/-- Admissibility of the cut rule for all fourteen classical G3 modal sequent calculi `G_L`. -/
theorem cut {Γ Γ' Δ Δ' : Multiset (Form Atm)} (A : Form Atm)
    (h₁ : CSeqProvable L Γ (A ::ₘ Δ)) (h₂ : CSeqProvable L (A ::ₘ Γ') Δ') :
    CSeqProvable L (Γ + Γ') (Δ + Δ') := by
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂
  exact cut_aux_bound A.complexity (d₁.height + d₂.height) A le_rfl d₁ d₂ le_rfl

end CutElimination

end CSeqDeriv

/-- Admissibility of the cut rule on `CSeqProvable`. -/
theorem CSeqProvable.cut {Atm : Type u} {L : ModalSystem}
    {Γ Γ' Δ Δ' : Multiset (Form Atm)} (A : Form Atm)
    (h₁ : CSeqProvable L Γ (A ::ₘ Δ)) (h₂ : CSeqProvable L (A ::ₘ Γ') Δ') :
    CSeqProvable L (Γ + Γ') (Δ + Δ') :=
  CSeqDeriv.cut A h₁ h₂

end Papers.arxiv_2210_09937
