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
public import Papers.arxiv_2210_09937.ConstructiveHilbert
public import Papers.arxiv_2210_09937.ConstructiveSequent

import Papers.arxiv_2210_09937.ConstructiveSequentContraction
import Papers.arxiv_2210_09937.ConstructiveSequentEquiv
import Mathlib.Data.Multiset.ZeroCons

/-!
# Constructive Craig Interpolation for Wijesekera-Style Modal Logics

Constructive syntactic proof of Craig interpolation (`wlProvable_craig_interpolation`) for all
fourteen Wijesekera-style constructive modal logics (`WM` through `WKT`) studied in Tiziano
Dalmonte, *Wijesekera-style constructive modal logics* (`arXiv:2210.09937`, Sec. 3.3).

Interpolation is established by strong induction on derivation height across all 28 rules of the
cut-free single-succedent sequent calculus `WSeqDeriv` via the repaired sequent-splitting lemma
`wSeqProvable_craig_split`.

## Main declarations

- `Papers.arxiv_2210_09937.HasCraigInterpolation`,
  `Papers.arxiv_2210_09937.hasCraigInterpolation_def`,
  `Papers.arxiv_2210_09937.hasCraigInterpolation_iff`: Craig interpolation property for
  `WLProvable L` over the variable-and-falsum alphabet `Form.varSet`.
- `Papers.arxiv_2210_09937.wSeqProvable_craig_split`: repaired sequent-splitting interpolation
  lemma for partitions `Γ₁ + Γ₂ ⇒ Δ` with `Γ₁ ≠ 0` and `Γ₂ ≠ 0 ∨ Δ ≠ none`.
- `Papers.arxiv_2210_09937.wlProvable_craig_interpolation`: Craig interpolation theorem for all
  fourteen constructive W-logics `WLProvable L`.

## Source correspondence

- Craig interpolation definition, sequent-splitting lemma, and main interpolation theorem
  (Sec. 3.3, `arXiv:2210.09937`): `HasCraigInterpolation`, `wSeqProvable_craig_split`,
  `wlProvable_craig_interpolation`.

## Formalization Notes

`wSeqProvable_craig_split` includes the nonemptiness side conditions `Γ₁ ≠ 0` and
`Γ₂ ≠ 0 ∨ Δ ≠ none` so that `none` (`⊥`) belongs to the shared interpolation alphabet
`Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ)` (see `Errata.lean` and
`README.md#formalization-notes`). These side conditions hold automatically in
`wlProvable_craig_interpolation`, where
`Γ₁ = {A}` and `Δ = some B`.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Craig Interpolation Property -/

/-- Craig interpolation property for `WLProvable L`: every provable implication `A → B` admits an
interpolant `C` with `⊢_{WL} A → C`, `⊢_{WL} C → B`, and `var(C) ⊆ var(A) ∩ var(B)`. -/
def HasCraigInterpolation {Atm : Type u} (L : ModalSystem) : Prop :=
  ∀ A B : Form Atm, WLProvable L (A.imp B) →
    ∃ C : Form Atm, WLProvable L (A.imp C) ∧ WLProvable L (C.imp B) ∧
      C.varSet ⊆ A.varSet ∩ B.varSet

/-- Definitional expansion of `HasCraigInterpolation`. -/
lemma hasCraigInterpolation_def {Atm : Type u} (L : ModalSystem) :
    HasCraigInterpolation (Atm := Atm) L =
      ∀ A B : Form Atm, WLProvable L (A.imp B) →
        ∃ C : Form Atm, WLProvable L (A.imp C) ∧ WLProvable L (C.imp B) ∧
          C.varSet ⊆ A.varSet ∩ B.varSet := by
  rfl

@[simp, grind =] theorem hasCraigInterpolation_iff {Atm : Type u} {L : ModalSystem} :
    HasCraigInterpolation (Atm := Atm) L ↔
      ∀ A B : Form Atm, WLProvable L (A.imp B) →
        ∃ C : Form Atm, WLProvable L (A.imp C) ∧ WLProvable L (C.imp B) ∧
          C.varSet ⊆ A.varSet ∩ B.varSet := by
  rfl

/-! ### Partitioning and Rule-Case Interpolation Helpers -/

section CraigHelpers

variable {Atm : Type u} {L : ModalSystem}

private lemma cons2_swap {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = b ::ₘ c ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b, Multiset.cons_swap a c]

private lemma none_mem_craigAlpha {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) :
    (none : Option Atm) ∈
      Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero h₁
  refine ⟨⟨A, hA, Form.none_mem_varSet A⟩, ?_⟩
  rcases h₂ with hΓ₂ | hΔ
  · obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hΓ₂
    exact Or.inl ⟨B, hB, Form.none_mem_varSet B⟩
  · cases Δ with
    | none => exact absurd rfl hΔ
    | some C => exact Or.inr (Form.none_mem_varSet C)

private lemma craig_of_bot {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hb : WSeqProvable L Γ₁ (some .bot)) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  refine ⟨.bot, hb, ⟨.botL Γ₂ Δ⟩, ?_⟩
  rw [Form.varSet_bot, Set.singleton_subset_iff]
  exact none_mem_craigAlpha h₁ h₂

private lemma craig_of_none {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hn : WSeqProvable L Γ₁ none) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) :=
  craig_of_bot h₁ h₂ (WSeqProvable.wkR (some .bot) hn)

private lemma craig_of_top {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (ht : WSeqProvable L Γ₂ Δ) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  refine ⟨.top, ⟨.impR (.botL Γ₁ (some .bot))⟩, WSeqProvable.wkL .top ht, ?_⟩
  rw [Form.varSet_top, Set.singleton_subset_iff]
  exact none_mem_craigAlpha h₁ h₂

private lemma varSet_craig_mono {C : Form Atm} {V₁ V₂ W₁ W₂ : Set (Option Atm)}
    (hC : C.varSet ⊆ V₁ ∩ V₂) (hV : V₁ ⊆ W₁) (hW : V₂ ⊆ W₂) :
    C.varSet ⊆ W₁ ∩ W₂ :=
  hC.trans (Set.inter_subset_inter hV hW)

private lemma varSet_craig_mono_flip {C : Form Atm} {V₁ V₂ W₁ W₂ : Set (Option Atm)}
    (hC : C.varSet ⊆ V₂ ∩ V₁) (hV : V₁ ⊆ W₁) (hW : V₂ ⊆ W₂) :
    C.varSet ⊆ W₁ ∩ W₂ :=
  varSet_craig_mono (by rwa [Set.inter_comm]) hV hW

private lemma split_cons {α : Type u} {P : α} {Γ Γ₁ Γ₂ : Multiset α}
    (h : P ::ₘ Γ = Γ₁ + Γ₂) :
    (∃ Γ₁', Γ₁ = P ::ₘ Γ₁' ∧ Γ = Γ₁' + Γ₂) ∨
      (∃ Γ₂', Γ₂ = P ::ₘ Γ₂' ∧ Γ = Γ₁ + Γ₂') := by
  classical
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self P Γ) with hP | hP
  · refine Or.inl ⟨Γ₁.erase P, (Multiset.cons_erase hP).symm, ?_⟩
    have he := congrArg (·.erase P) h
    rw [Multiset.erase_cons_head, Multiset.add_comm Γ₁ Γ₂, Multiset.erase_add_right_pos _ hP,
      Multiset.add_comm] at he
    exact he
  · refine Or.inr ⟨Γ₂.erase P, (Multiset.cons_erase hP).symm, ?_⟩
    have he := congrArg (·.erase P) h
    rwa [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hP] at he

private lemma split_two_cons {α : Type u} {P Q : α} {Γ Γ₁ Γ₂ : Multiset α}
    (h : P ::ₘ Q ::ₘ Γ = Γ₁ + Γ₂) :
    (∃ Γ₁', Γ₁ = P ::ₘ Q ::ₘ Γ₁' ∧ Γ = Γ₁' + Γ₂) ∨
      (∃ Γ₂', Γ₂ = P ::ₘ Q ::ₘ Γ₂' ∧ Γ = Γ₁ + Γ₂') ∨
      (∃ Γ₁' Γ₂', Γ₁ = P ::ₘ Γ₁' ∧ Γ₂ = Q ::ₘ Γ₂' ∧ Γ = Γ₁' + Γ₂') ∨
      (∃ Γ₁' Γ₂', Γ₁ = Q ::ₘ Γ₁' ∧ Γ₂ = P ::ₘ Γ₂' ∧ Γ = Γ₁' + Γ₂') := by
  rcases split_cons h with ⟨Γ₁', rfl, h'⟩ | ⟨Γ₂', rfl, h'⟩
  · rcases split_cons h' with ⟨Γ₁'', rfl, h''⟩ | ⟨Γ₂', rfl, h''⟩
    · exact Or.inl ⟨Γ₁'', rfl, h''⟩
    · exact Or.inr (Or.inr (Or.inl ⟨Γ₁', Γ₂', rfl, rfl, h''⟩))
  · rcases split_cons h' with ⟨Γ₁', rfl, h''⟩ | ⟨Γ₂'', rfl, h''⟩
    · exact Or.inr (Or.inr (Or.inr ⟨Γ₁', Γ₂', rfl, rfl, h''⟩))
    · exact Or.inr (Or.inl ⟨Γ₂'', rfl, h''⟩)

private lemma split_boxMultiset_add {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)}
    (h : boxMultiset Λ + Γ' = Γ₁ + Γ₂) :
    ∃ Λ₁ Λ₂ Γ₁' Γ₂' : Multiset (Form Atm),
      Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = boxMultiset Λ₁ + Γ₁' ∧ Γ₂ = boxMultiset Λ₂ + Γ₂' := by
  induction Λ using Multiset.induction_on generalizing Γ₁ Γ₂ with
  | empty =>
    rw [boxMultiset_zero, Multiset.zero_add] at h
    exact ⟨0, 0, Γ₁, Γ₂, by simp, h, by simp, by simp⟩
  | cons A Λ₀ ih =>
    rw [boxMultiset_cons, Multiset.cons_add] at h
    rcases split_cons h with ⟨Γ₁r, rfl, h'⟩ | ⟨Γ₂r, rfl, h'⟩
    · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨A ::ₘ Λ₁, Λ₂, Γ₁', Γ₂', by rw [Multiset.cons_add], rfl,
        by rw [boxMultiset_cons, Multiset.cons_add], rfl⟩
    · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := ih h'
      exact ⟨Λ₁, A ::ₘ Λ₂, Γ₁', Γ₂', by rw [Multiset.add_cons], rfl, rfl,
        by rw [boxMultiset_cons, Multiset.cons_add]⟩

private lemma split_cons_boxMultiset_add {M : Form Atm}
    {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)} (h : M ::ₘ (boxMultiset Λ + Γ') = Γ₁ + Γ₂) :
    (∃ Λ₁ Λ₂ Γ₁' Γ₂' : Multiset (Form Atm),
      Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = M ::ₘ (boxMultiset Λ₁ + Γ₁') ∧ Γ₂ = boxMultiset Λ₂ + Γ₂') ∨
    (∃ Λ₁ Λ₂ Γ₁' Γ₂' : Multiset (Form Atm),
      Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = boxMultiset Λ₁ + Γ₁' ∧ Γ₂ = M ::ₘ (boxMultiset Λ₂ + Γ₂')) := by
  rcases split_cons h with ⟨Γ₁r, rfl, h'⟩ | ⟨Γ₂r, rfl, h'⟩
  · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add h'
    exact Or.inl ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩
  · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add h'
    exact Or.inr ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩

private lemma split_two_cons_boxMultiset_add {P Q : Form Atm}
    {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)} (h : P ::ₘ Q ::ₘ (boxMultiset Λ + Γ') = Γ₁ + Γ₂) :
    (∃ Λ₁ Λ₂ Γ₁' Γ₂', Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = P ::ₘ Q ::ₘ (boxMultiset Λ₁ + Γ₁') ∧ Γ₂ = boxMultiset Λ₂ + Γ₂') ∨
    (∃ Λ₁ Λ₂ Γ₁' Γ₂', Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = boxMultiset Λ₁ + Γ₁' ∧ Γ₂ = P ::ₘ Q ::ₘ (boxMultiset Λ₂ + Γ₂')) ∨
    (∃ Λ₁ Λ₂ Γ₁' Γ₂', Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = P ::ₘ (boxMultiset Λ₁ + Γ₁') ∧ Γ₂ = Q ::ₘ (boxMultiset Λ₂ + Γ₂')) ∨
    (∃ Λ₁ Λ₂ Γ₁' Γ₂', Λ = Λ₁ + Λ₂ ∧ Γ' = Γ₁' + Γ₂' ∧
      Γ₁ = Q ::ₘ (boxMultiset Λ₁ + Γ₁') ∧ Γ₂ = P ::ₘ (boxMultiset Λ₂ + Γ₂')) := by
  rcases split_two_cons h with
    ⟨Γ₁r, rfl, h'⟩ | ⟨Γ₂r, rfl, h'⟩ | ⟨Γ₁r, Γ₂r, rfl, rfl, h'⟩ | ⟨Γ₁r, Γ₂r, rfl, rfl, h'⟩
  · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add h'
    exact Or.inl ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩
  · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add h'
    exact Or.inr (Or.inl ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩)
  · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add h'
    exact Or.inr (Or.inr (Or.inl ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩))
  · obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add h'
    exact Or.inr (Or.inr (Or.inr ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩))

private lemma wSeq_box_multiset (hc : L.hasC = true) {Λ : Multiset (Form Atm)} (hΛ : Λ ≠ 0)
    (Γ' : Multiset (Form Atm)) {C' : Form Atm} (h : WSeqProvable L Λ (some C')) :
    WSeqProvable L (boxMultiset Λ + Γ') (some (.box C')) := by
  cases hn : L.hasN
  · classical
    obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero hΛ
    have hEq : X ::ₘ Λ.erase X = Λ := Multiset.cons_erase hX
    obtain ⟨d⟩ := h
    rw [← hEq] at d
    have hd := WSeqDeriv.cBox hc hn (Λ.erase X) Γ' d
    rw [← Multiset.cons_add, ← boxMultiset_cons, hEq] at hd
    exact ⟨hd⟩
  · obtain ⟨d⟩ := h
    exact ⟨.kBox hc hn Λ Γ' d⟩

private def castΓ {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h : Γ₁ = Γ₂) (d : WSeqDeriv L Γ₁ Δ) : WSeqDeriv L Γ₂ Δ :=
  h ▸ d

@[simp] private lemma height_castΓ {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h : Γ₁ = Γ₂) (d : WSeqDeriv L Γ₁ Δ) : (castΓ h d).height = d.height := by
  subst h; rfl

private abbrev CraigIH (Atm : Type u) (L : ModalSystem) (n : ℕ) : Prop :=
  ∀ {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)},
    Γ₁ ≠ 0 → (Γ₂ ≠ 0 ∨ Δ ≠ none) →
    ∀ d : WSeqDeriv L (Γ₁ + Γ₂) Δ, d.height < n →
      ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
        C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ)

private lemma ih_cast {n : ℕ} (ih : CraigIH Atm L n)
    {Γ₀ Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hEq : Γ₀ = Γ₁ + Γ₂)
    (d : WSeqDeriv L Γ₀ Δ) (hd : d.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) :=
  ih h₁ h₂ (castΓ hEq d) (by simpa only [height_castΓ] using hd)

private lemma craig_impL {n : ℕ} (ih : CraigIH Atm L n)
    {Γ Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hΓ : A.imp B ::ₘ Γ = Γ₁ + Γ₂)
    (d₁ : WSeqDeriv L (A.imp B ::ₘ Γ) (some A)) (d₂ : WSeqDeriv L (B ::ₘ Γ) Δ)
    (hd₁ : d₁.height < n) (hd₂ : d₂.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_cons hΓ with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · by_cases hΓ₂ : Γ₂ = 0
    · subst hΓ₂
      obtain ⟨C₂, ⟨dC₂⟩, hR₂, hV₂⟩ := ih_cast (Γ₁ := B ::ₘ Γ₁') (Γ₂ := 0) ih
        Multiset.cons_ne_zero h₂ (by simp) d₂ hd₂
      have d₁' : WSeqDeriv L (A.imp B ::ₘ Γ₁') (some A) :=
        castΓ (by rw [Multiset.add_zero]) d₁
      refine ⟨C₂, ⟨.impL d₁' dC₂⟩, hR₂, varSet_craig_mono hV₂ ?_ Set.Subset.rfl⟩
      intro x hx
      simp only [Form.varSetMultiset_cons, Form.varSet_imp, Set.mem_union] at hx ⊢
      tauto
    · obtain ⟨C₁, hL₁, ⟨dR₁⟩, hV₁⟩ := ih_cast (Γ₁ := Γ₂) (Γ₂ := A.imp B ::ₘ Γ₁') ih
        hΓ₂ (Or.inr (Option.some_ne_none A))
        (by rw [← Multiset.cons_add, Multiset.add_comm]) d₁ hd₁
      obtain ⟨C₂, hL₂, ⟨dR₂⟩, hV₂⟩ := ih_cast (Γ₁ := B ::ₘ Γ₁') (Γ₂ := Γ₂) ih
        Multiset.cons_ne_zero h₂ (by rw [Multiset.cons_add]) d₂ hd₂
      obtain ⟨dC₁⟩ := WSeqProvable.wkL (C₁.imp C₂) hL₁
      obtain ⟨dL₂⟩ := WSeqProvable.wkL C₁ hL₂
      rw [Multiset.cons_swap C₁ (A.imp B)] at dR₁
      rw [Multiset.cons_swap C₁ B] at dL₂
      have dL : WSeqDeriv L (C₁ ::ₘ (A.imp B ::ₘ Γ₁')) (some C₂) := by
        rw [Multiset.cons_swap]; exact .impL dR₁ dL₂
      refine ⟨C₁.imp C₂, ⟨.impR dL⟩, ⟨.impL dC₁ dR₂⟩, ?_⟩
      rw [Form.varSet_imp]
      refine Set.union_subset ?_ ?_
      · refine varSet_craig_mono_flip hV₁ ?_ Set.subset_union_left
        intro x hx
        simp only [Form.varSetOpt_some, Form.varSetMultiset_cons, Form.varSet_imp,
          Set.mem_union] at hx ⊢
        tauto
      · refine varSet_craig_mono hV₂ ?_ Set.Subset.rfl
        intro x hx
        simp only [Form.varSetMultiset_cons, Form.varSet_imp, Set.mem_union] at hx ⊢
        tauto
  · obtain ⟨C₁, ⟨dL₁⟩, hR₁, hV₁⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := A.imp B ::ₘ Γ₂') ih
      h₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons]) d₁ hd₁
    obtain ⟨C₂, ⟨dL₂⟩, hR₂, hV₂⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := B ::ₘ Γ₂') ih
      h₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons]) d₂ hd₂
    obtain ⟨dR₁⟩ := WSeqProvable.wkL C₂ hR₁
    obtain ⟨dR₂⟩ := WSeqProvable.wkL C₁ hR₂
    rw [Multiset.cons_swap C₂ C₁, ← cons2_swap (A.imp B) C₁ C₂] at dR₁
    rw [← cons2_swap B C₁ C₂] at dR₂
    have dR : WSeqDeriv L (C₁ ::ₘ C₂ ::ₘ (A.imp B ::ₘ Γ₂')) Δ := by
      rw [← cons2_swap (A.imp B) C₁ C₂]; exact .impL dR₁ dR₂
    refine ⟨C₁.and C₂, ⟨.andR dL₁ dL₂⟩, ⟨.andL dR⟩, ?_⟩
    rw [Form.varSet_and]
    refine Set.union_subset ?_ ?_
    · refine varSet_craig_mono hV₁ Set.Subset.rfl ?_
      intro x hx
      simp only [Form.varSetOpt_some, Form.varSetMultiset_cons, Form.varSet_imp,
        Set.mem_union] at hx ⊢
      tauto
    · refine varSet_craig_mono hV₂ Set.Subset.rfl ?_
      intro x hx
      simp only [Form.varSetMultiset_cons, Form.varSet_imp, Set.mem_union] at hx ⊢
      tauto

private lemma craig_andL {n : ℕ} (ih : CraigIH Atm L n)
    {Γ Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hΓ : A.and B ::ₘ Γ = Γ₁ + Γ₂)
    (d₀ : WSeqDeriv L (A ::ₘ B ::ₘ Γ) Δ) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_cons hΓ with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · obtain ⟨C, ⟨dL⟩, hR, hV⟩ := ih_cast (Γ₁ := A ::ₘ B ::ₘ Γ₁') (Γ₂ := Γ₂) ih
      Multiset.cons_ne_zero h₂ (by rw [Multiset.cons_add, Multiset.cons_add]) d₀ hd₀
    refine ⟨C, ⟨.andL dL⟩, hR, varSet_craig_mono hV ?_ Set.Subset.rfl⟩
    simp only [Form.varSetMultiset_cons, Form.varSet_and, Set.union_assoc]
    exact Set.Subset.rfl
  · obtain ⟨C, hL, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := A ::ₘ B ::ₘ Γ₂') ih
      h₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons, Multiset.add_cons]) d₀ hd₀
    rw [cons2_swap C A B] at dR
    have dR' : WSeqDeriv L (C ::ₘ (A.and B ::ₘ Γ₂')) Δ := by
      rw [Multiset.cons_swap]; exact .andL dR
    refine ⟨C, hL, ⟨dR'⟩, varSet_craig_mono hV Set.Subset.rfl ?_⟩
    simp only [Form.varSetMultiset_cons, Form.varSet_and, Set.union_assoc]
    exact Set.Subset.rfl

private lemma craig_orL {n : ℕ} (ih : CraigIH Atm L n)
    {Γ Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hΓ : A.or B ::ₘ Γ = Γ₁ + Γ₂)
    (d₁ : WSeqDeriv L (A ::ₘ Γ) Δ) (d₂ : WSeqDeriv L (B ::ₘ Γ) Δ)
    (hd₁ : d₁.height < n) (hd₂ : d₂.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_cons hΓ with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · obtain ⟨C₁, ⟨dL₁⟩, ⟨dR₁⟩, hV₁⟩ := ih_cast (Γ₁ := A ::ₘ Γ₁') (Γ₂ := Γ₂) ih
      Multiset.cons_ne_zero h₂ (by rw [Multiset.cons_add]) d₁ hd₁
    obtain ⟨C₂, ⟨dL₂⟩, ⟨dR₂⟩, hV₂⟩ := ih_cast (Γ₁ := B ::ₘ Γ₁') (Γ₂ := Γ₂) ih
      Multiset.cons_ne_zero h₂ (by rw [Multiset.cons_add]) d₂ hd₂
    refine ⟨C₁.or C₂, ⟨.orL (.orR₁ dL₁) (.orR₂ dL₂)⟩, ⟨.orL dR₁ dR₂⟩, ?_⟩
    rw [Form.varSet_or]
    refine Set.union_subset ?_ ?_ <;> refine varSet_craig_mono (by assumption) ?_ Set.Subset.rfl
    · intro x hx; simp only [Form.varSetMultiset_cons, Form.varSet_or, Set.mem_union] at hx ⊢
      tauto
    · intro x hx; simp only [Form.varSetMultiset_cons, Form.varSet_or, Set.mem_union] at hx ⊢
      tauto
  · obtain ⟨C₁, ⟨dL₁⟩, hR₁, hV₁⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := A ::ₘ Γ₂') ih
      h₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons]) d₁ hd₁
    obtain ⟨C₂, ⟨dL₂⟩, hR₂, hV₂⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := B ::ₘ Γ₂') ih
      h₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons]) d₂ hd₂
    obtain ⟨dR₁⟩ := WSeqProvable.wkL C₂ hR₁
    obtain ⟨dR₂⟩ := WSeqProvable.wkL C₁ hR₂
    rw [Multiset.cons_swap C₂ C₁, ← cons2_swap A C₁ C₂] at dR₁
    rw [← cons2_swap B C₁ C₂] at dR₂
    have dR : WSeqDeriv L (C₁ ::ₘ C₂ ::ₘ (A.or B ::ₘ Γ₂')) Δ := by
      rw [← cons2_swap (A.or B) C₁ C₂]; exact .orL dR₁ dR₂
    refine ⟨C₁.and C₂, ⟨.andR dL₁ dL₂⟩, ⟨.andL dR⟩, ?_⟩
    rw [Form.varSet_and]
    refine Set.union_subset ?_ ?_ <;> refine varSet_craig_mono (by assumption) Set.Subset.rfl ?_
    · intro x hx; simp only [Form.varSetMultiset_cons, Form.varSet_or, Set.mem_union] at hx ⊢
      tauto
    · intro x hx; simp only [Form.varSetMultiset_cons, Form.varSet_or, Set.mem_union] at hx ⊢
      tauto

private lemma craig_dualAndM {n : ℕ} (ih : CraigIH Atm L n)
    (hnc : L.hasC = false) {Γ' Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    {A B : Form Atm} (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none)
    (hΓ : .box A ::ₘ .dia B ::ₘ Γ' = Γ₁ + Γ₂) (d₀ : WSeqDeriv L {A, B} none)
    (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_two_cons hΓ with
    ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩ | ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩ | ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩
  · exact craig_of_none h₁ h₂ ⟨.dualAndM hnc Γ₁' none d₀⟩
  · exact craig_of_top h₁ h₂ ⟨.dualAndM hnc Γ₂' Δ d₀⟩
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := {A}) (Γ₂ := {B}) ih
      (Multiset.singleton_ne_zero A) (Or.inl (Multiset.singleton_ne_zero B))
      (by simp [Multiset.insert_eq_cons]) d₀ hd₀
    rw [← Multiset.insert_eq_cons] at dR
    refine ⟨.box C', ⟨.mBox hnc Γ₁' dL⟩, ⟨.dualAndM hnc Γ₂' Δ dR⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_singleton, Form.varSetMultiset_cons, Form.varSet_box]
      exact Set.subset_union_left
    · simp only [Form.varSetMultiset_singleton, Form.varSetOpt_none, Set.union_empty,
        Form.varSetMultiset_cons, Form.varSet_dia]
      exact Set.subset_union_left.trans Set.subset_union_left
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := {B}) (Γ₂ := {A}) ih
      (Multiset.singleton_ne_zero B) (Or.inl (Multiset.singleton_ne_zero A))
      (by rw [Multiset.pair_comm]; simp [Multiset.insert_eq_cons]) d₀ hd₀
    rw [← Multiset.insert_eq_cons, Multiset.pair_comm] at dR
    have dR' : WSeqDeriv L (.dia C' ::ₘ .box A ::ₘ Γ₂') Δ := by
      rw [Multiset.cons_swap]; exact .dualAndM hnc Γ₂' Δ dR
    refine ⟨.dia C', ⟨.mDia hnc Γ₁' dL⟩, ⟨dR'⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_singleton, Form.varSetMultiset_cons, Form.varSet_dia]
      exact Set.subset_union_left
    · simp only [Form.varSetMultiset_singleton, Form.varSetOpt_none, Set.union_empty,
        Form.varSetMultiset_cons, Form.varSet_box]
      exact Set.subset_union_left.trans Set.subset_union_left

private lemma craig_dBox {n : ℕ} (ih : CraigIH Atm L n)
    (hnc : L.hasC = false) (hd : L.hasD = true) {Γ' Γ₁ Γ₂ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} {A B : Form Atm} (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none)
    (hΓ : .box A ::ₘ .box B ::ₘ Γ' = Γ₁ + Γ₂) (d₀ : WSeqDeriv L {A, B} none)
    (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_two_cons hΓ with
    ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩ | ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩ | ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩
  · exact craig_of_none h₁ h₂ ⟨.dBox hnc hd Γ₁' none d₀⟩
  · exact craig_of_top h₁ h₂ ⟨.dBox hnc hd Γ₂' Δ d₀⟩
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := {A}) (Γ₂ := {B}) ih
      (Multiset.singleton_ne_zero A) (Or.inl (Multiset.singleton_ne_zero B))
      (by simp [Multiset.insert_eq_cons]) d₀ hd₀
    rw [← Multiset.insert_eq_cons] at dR
    refine ⟨.box C', ⟨.mBox hnc Γ₁' dL⟩, ⟨.dBox hnc hd Γ₂' Δ dR⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_singleton, Form.varSetMultiset_cons, Form.varSet_box]
      exact Set.subset_union_left
    · simp only [Form.varSetMultiset_singleton, Form.varSetOpt_none, Set.union_empty,
        Form.varSetMultiset_cons, Form.varSet_box]
      exact Set.subset_union_left.trans Set.subset_union_left
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := {B}) (Γ₂ := {A}) ih
      (Multiset.singleton_ne_zero B) (Or.inl (Multiset.singleton_ne_zero A))
      (by rw [Multiset.pair_comm]; simp [Multiset.insert_eq_cons]) d₀ hd₀
    rw [← Multiset.insert_eq_cons] at dR
    refine ⟨.box C', ⟨.mBox hnc Γ₁' dL⟩, ⟨.dBox hnc hd Γ₂' Δ dR⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_singleton, Form.varSetMultiset_cons, Form.varSet_box]
      exact Set.subset_union_left
    · simp only [Form.varSetMultiset_singleton, Form.varSetOpt_none, Set.union_empty,
        Form.varSetMultiset_cons, Form.varSet_box]
      exact Set.subset_union_left.trans Set.subset_union_left

private lemma craig_cBox {n : ℕ} (ih : CraigIH Atm L n)
    (hc : L.hasC = true) (hnn : L.hasN = false) {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)}
    {A B : Form Atm} (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ (some (.box B) : Option (Form Atm)) ≠ none)
    (hΓ : .box A ::ₘ (boxMultiset Λ + Γ') = Γ₁ + Γ₂) (d₀ : WSeqDeriv L (A ::ₘ Λ) (some B))
    (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) (some (.box B)) ∧
      C.varSet ⊆
        Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt (some (.box B))) := by
  rcases split_cons_boxMultiset_add hΓ with
    ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ | ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := A ::ₘ Λ₁) (Γ₂ := Λ₂) ih
      Multiset.cons_ne_zero (Or.inr (Option.some_ne_none B)) (by rw [Multiset.cons_add]) d₀ hd₀
    refine ⟨.box C', ⟨.cBox hc hnn Λ₁ Γ₁' dL⟩, ⟨.cBox hc hnn Λ₂ Γ₂' dR⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_cons, Form.varSetMultiset_add, varSetMultiset_boxMultiset,
        Form.varSet_box]
      exact Set.union_subset_union_right _ Set.subset_union_left
    · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset, Form.varSetOpt_some,
        Form.varSet_box]
      exact Set.union_subset_union_left _ Set.subset_union_left
  · by_cases hΛ₁ : Λ₁ = 0
    · subst hΛ₁
      simp only [Multiset.zero_add] at d₀
      exact craig_of_top h₁ h₂ ⟨.cBox hc hnn Λ₂ Γ₂' d₀⟩
    · obtain ⟨C', hL, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Λ₁) (Γ₂ := A ::ₘ Λ₂) ih
        hΛ₁ (Or.inr (Option.some_ne_none B)) (by rw [Multiset.add_cons]) d₀ hd₀
      rw [Multiset.cons_swap C' A Λ₂] at dR
      have dR' : WSeqDeriv L (.box C' ::ₘ .box A ::ₘ (boxMultiset Λ₂ + Γ₂')) (some (.box B)) := by
        rw [Multiset.cons_swap, ← Multiset.cons_add, ← boxMultiset_cons]
        exact .cBox hc hnn (C' ::ₘ Λ₂) Γ₂' dR
      refine ⟨.box C', wSeq_box_multiset hc hΛ₁ Γ₁' hL, ⟨dR'⟩, ?_⟩
      refine varSet_craig_mono hV ?_ ?_
      · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset]
        exact Set.subset_union_left
      · intro x hx; simp only [Form.varSetOpt_some, Form.varSet_box, Form.varSetMultiset_cons,
          Form.varSetMultiset_add, varSetMultiset_boxMultiset, Set.mem_union] at hx ⊢; tauto

private lemma craig_ckDia {n : ℕ} (ih : CraigIH Atm L n)
    (hc : L.hasC = true) {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)} {A B : Form Atm}
    (mkDia : ∀ {X Y : Form Atm} (Λ₀ Γ₀ : Multiset (Form Atm)),
      WSeqDeriv L (X ::ₘ Λ₀) (some Y) →
      WSeqDeriv L (.dia X ::ₘ (boxMultiset Λ₀ + Γ₀)) (some (.dia Y)))
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ (some (.dia B) : Option (Form Atm)) ≠ none)
    (hΓ : .dia A ::ₘ (boxMultiset Λ + Γ') = Γ₁ + Γ₂) (d₀ : WSeqDeriv L (A ::ₘ Λ) (some B))
    (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) (some (.dia B)) ∧
      C.varSet ⊆
        Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt (some (.dia B))) := by
  rcases split_cons_boxMultiset_add hΓ with
    ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ | ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := A ::ₘ Λ₁) (Γ₂ := Λ₂) ih
      Multiset.cons_ne_zero (Or.inr (Option.some_ne_none B)) (by rw [Multiset.cons_add]) d₀ hd₀
    refine ⟨.dia C', ⟨mkDia Λ₁ Γ₁' dL⟩, ⟨mkDia Λ₂ Γ₂' dR⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_cons, Form.varSetMultiset_add, varSetMultiset_boxMultiset,
        Form.varSet_dia]
      exact Set.union_subset_union_right _ Set.subset_union_left
    · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset, Form.varSetOpt_some,
        Form.varSet_dia]
      exact Set.union_subset_union_left _ Set.subset_union_left
  · by_cases hΛ₁ : Λ₁ = 0
    · subst hΛ₁
      simp only [Multiset.zero_add] at d₀
      exact craig_of_top h₁ h₂ ⟨mkDia Λ₂ Γ₂' d₀⟩
    · obtain ⟨C', hL, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Λ₁) (Γ₂ := A ::ₘ Λ₂) ih
        hΛ₁ (Or.inr (Option.some_ne_none B)) (by rw [Multiset.add_cons]) d₀ hd₀
      rw [Multiset.cons_swap C' A Λ₂] at dR
      have dR' : WSeqDeriv L (.box C' ::ₘ .dia A ::ₘ (boxMultiset Λ₂ + Γ₂')) (some (.dia B)) := by
        rw [Multiset.cons_swap, ← Multiset.cons_add, ← boxMultiset_cons]
        exact mkDia (C' ::ₘ Λ₂) Γ₂' dR
      refine ⟨.box C', wSeq_box_multiset hc hΛ₁ Γ₁' hL, ⟨dR'⟩, ?_⟩
      refine varSet_craig_mono hV ?_ ?_
      · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset]
        exact Set.subset_union_left
      · intro x hx; simp only [Form.varSetOpt_some, Form.varSet_dia, Form.varSetMultiset_cons,
          Form.varSetMultiset_add, varSetMultiset_boxMultiset, Set.mem_union] at hx ⊢; tauto

private lemma craig_dualAndC {n : ℕ} (ih : CraigIH Atm L n)
    (hc : L.hasC = true) (hnn : L.hasN = false) {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} {A B : Form Atm} (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none)
    (hΓ : .box A ::ₘ .dia B ::ₘ (boxMultiset Λ + Γ') = Γ₁ + Γ₂)
    (d₀ : WSeqDeriv L (A ::ₘ B ::ₘ Λ) none) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  classical
  rcases split_two_cons_boxMultiset_add hΓ with
    ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ | ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ |
    ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ | ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩
  · by_cases hΛ₂ : Λ₂ = 0
    · subst hΛ₂
      simp only [Multiset.add_zero] at d₀
      exact craig_of_none h₁ h₂ ⟨.dualAndC hc hnn Λ₁ Γ₁' none d₀⟩
    · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := A ::ₘ B ::ₘ Λ₁) (Γ₂ := Λ₂) ih
        Multiset.cons_ne_zero (Or.inl hΛ₂) (by rw [Multiset.cons_add, Multiset.cons_add]) d₀ hd₀
      rw [Multiset.cons_swap A B Λ₁] at dL
      have dL' : WSeqDeriv L (.box A ::ₘ .dia B ::ₘ (boxMultiset Λ₁ + Γ₁')) (some (.dia C')) := by
        rw [Multiset.cons_swap, ← Multiset.cons_add, ← boxMultiset_cons]
        exact .cDia hc hnn (A ::ₘ Λ₁) Γ₁' dL
      obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero hΛ₂
      have hEq : X ::ₘ Λ₂.erase X = Λ₂ := Multiset.cons_erase hX
      have dR' : WSeqDeriv L (.dia C' ::ₘ (boxMultiset Λ₂ + Γ₂')) Δ := by
        rw [← hEq, Multiset.cons_swap C' X] at dR
        have hd := WSeqDeriv.dualAndC hc hnn (Λ₂.erase X) Γ₂' Δ dR
        rwa [Multiset.cons_swap, ← Multiset.cons_add, ← boxMultiset_cons, hEq] at hd
      refine ⟨.dia C', ⟨dL'⟩, ⟨dR'⟩, ?_⟩
      refine varSet_craig_mono hV ?_ ?_
      · intro x hx; simp only [Form.varSetMultiset_cons, Form.varSetMultiset_add, Form.varSet_box,
          Form.varSet_dia, varSetMultiset_boxMultiset, Set.mem_union] at hx ⊢; tauto
      · intro x hx; simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_add,
          varSetMultiset_boxMultiset, Set.mem_union] at hx ⊢; tauto
  · by_cases hΛ₁ : Λ₁ = 0
    · subst hΛ₁
      simp only [Multiset.zero_add] at d₀
      exact craig_of_top h₁ h₂ ⟨.dualAndC hc hnn Λ₂ Γ₂' Δ d₀⟩
    · obtain ⟨C', hL, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Λ₁) (Γ₂ := A ::ₘ B ::ₘ Λ₂) ih
        hΛ₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons, Multiset.add_cons]) d₀ hd₀
      rw [cons2_swap C' A B] at dR
      have dR' : WSeqDeriv L (.box C' ::ₘ .box A ::ₘ .dia B ::ₘ (boxMultiset Λ₂ + Γ₂')) Δ := by
        rw [cons2_swap (Form.box C') (Form.box A) (Form.dia B),
          ← Multiset.cons_add, ← boxMultiset_cons]
        exact .dualAndC hc hnn (C' ::ₘ Λ₂) Γ₂' Δ dR
      refine ⟨.box C', wSeq_box_multiset hc hΛ₁ Γ₁' hL, ⟨dR'⟩, ?_⟩
      refine varSet_craig_mono hV ?_ ?_
      · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset]
        exact Set.subset_union_left
      · intro x hx; simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_cons,
          Form.varSetMultiset_add, Form.varSet_box, Form.varSet_dia, varSetMultiset_boxMultiset,
          Set.mem_union] at hx ⊢; tauto
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := A ::ₘ Λ₁) (Γ₂ := B ::ₘ Λ₂) ih
      Multiset.cons_ne_zero (Or.inl Multiset.cons_ne_zero)
      (by rw [Multiset.cons_add, Multiset.add_cons]) d₀ hd₀
    refine ⟨.box C', ⟨.cBox hc hnn Λ₁ Γ₁' dL⟩, ⟨.dualAndC hc hnn Λ₂ Γ₂' Δ dR⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_cons, Form.varSetMultiset_add, varSetMultiset_boxMultiset,
        Form.varSet_box]
      exact Set.union_subset_union_right _ Set.subset_union_left
    · intro x hx; simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_cons,
        Form.varSetMultiset_add, Form.varSet_dia, varSetMultiset_boxMultiset,
        Set.mem_union] at hx ⊢; tauto
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := B ::ₘ Λ₁) (Γ₂ := A ::ₘ Λ₂) ih
      Multiset.cons_ne_zero (Or.inl Multiset.cons_ne_zero)
      (by rw [Multiset.cons_swap, Multiset.cons_add, Multiset.add_cons]) d₀ hd₀
    rw [Multiset.cons_swap C' A Λ₂] at dR
    have dR' : WSeqDeriv L (.dia C' ::ₘ .box A ::ₘ (boxMultiset Λ₂ + Γ₂')) Δ := by
      rw [Multiset.cons_swap]; exact .dualAndC hc hnn Λ₂ Γ₂' Δ dR
    refine ⟨.dia C', ⟨.cDia hc hnn Λ₁ Γ₁' dL⟩, ⟨dR'⟩, ?_⟩
    refine varSet_craig_mono hV ?_ ?_
    · simp only [Form.varSetMultiset_cons, Form.varSetMultiset_add, varSetMultiset_boxMultiset,
        Form.varSet_dia]
      exact Set.union_subset_union_right _ Set.subset_union_left
    · intro x hx; simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_cons,
        Form.varSetMultiset_add, Form.varSet_box, varSetMultiset_boxMultiset,
        Set.mem_union] at hx ⊢; tauto

private lemma craig_dualAndK {n : ℕ} (ih : CraigIH Atm L n)
    (hc : L.hasC = true) (hn : L.hasN = true) {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} {A : Form Atm} (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none)
    (hΓ : .dia A ::ₘ (boxMultiset Λ + Γ') = Γ₁ + Γ₂) (d₀ : WSeqDeriv L (A ::ₘ Λ) none)
    (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_cons_boxMultiset_add hΓ with
    ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ | ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩
  · by_cases hΛ₂ : Λ₂ = 0
    · subst hΛ₂
      simp only [Multiset.add_zero] at d₀
      exact craig_of_none h₁ h₂ ⟨.dualAndK hc hn Λ₁ Γ₁' none d₀⟩
    · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := A ::ₘ Λ₁) (Γ₂ := Λ₂) ih
        Multiset.cons_ne_zero (Or.inl hΛ₂) (by rw [Multiset.cons_add]) d₀ hd₀
      refine ⟨.dia C', ⟨.kDia hc hn Λ₁ Γ₁' dL⟩, ⟨.dualAndK hc hn Λ₂ Γ₂' Δ dR⟩, ?_⟩
      refine varSet_craig_mono hV ?_ ?_
      · simp only [Form.varSetMultiset_cons, Form.varSetMultiset_add, varSetMultiset_boxMultiset,
          Form.varSet_dia]
        exact Set.union_subset_union_right _ Set.subset_union_left
      · intro x hx; simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_add,
          varSetMultiset_boxMultiset, Set.mem_union] at hx ⊢; tauto
  · by_cases hΛ₁ : Λ₁ = 0
    · subst hΛ₁
      simp only [Multiset.zero_add] at d₀
      exact craig_of_top h₁ h₂ ⟨.dualAndK hc hn Λ₂ Γ₂' Δ d₀⟩
    · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Λ₁) (Γ₂ := A ::ₘ Λ₂) ih
        hΛ₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons]) d₀ hd₀
      rw [Multiset.cons_swap C' A Λ₂] at dR
      have dR' : WSeqDeriv L (.box C' ::ₘ .dia A ::ₘ (boxMultiset Λ₂ + Γ₂')) Δ := by
        rw [Multiset.cons_swap, ← Multiset.cons_add, ← boxMultiset_cons]
        exact .dualAndK hc hn (C' ::ₘ Λ₂) Γ₂' Δ dR
      refine ⟨.box C', ⟨.kBox hc hn Λ₁ Γ₁' dL⟩, ⟨dR'⟩, ?_⟩
      refine varSet_craig_mono hV ?_ ?_
      · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset]
        exact Set.subset_union_left
      · intro x hx; simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_cons,
          Form.varSetMultiset_add, Form.varSet_dia, varSetMultiset_boxMultiset,
          Set.mem_union] at hx ⊢; tauto

private lemma craig_tBox {n : ℕ} (ih : CraigIH Atm L n)
    (ht : L.hasT = true) {Γ Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A : Form Atm}
    (h₁ : Γ₁ ≠ 0) (hΓ : .box A ::ₘ Γ = Γ₁ + Γ₂)
    (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (d₀ : WSeqDeriv L (.box A ::ₘ A ::ₘ Γ) Δ) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  rcases split_cons hΓ with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
  · obtain ⟨C, ⟨dL⟩, hR, hV⟩ := ih_cast (Γ₁ := .box A ::ₘ A ::ₘ Γ₁') (Γ₂ := Γ₂) ih
      Multiset.cons_ne_zero h₂ (by rw [Multiset.cons_add, Multiset.cons_add]) d₀ hd₀
    refine ⟨C, ⟨.tBox ht Γ₁' (some C) dL⟩, hR, varSet_craig_mono hV ?_ Set.Subset.rfl⟩
    intro x hx; simp only [Form.varSetMultiset_cons, Form.varSet_box, Set.mem_union] at hx ⊢; tauto
  · obtain ⟨C, hL, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := .box A ::ₘ A ::ₘ Γ₂') ih
      h₁ (Or.inl Multiset.cons_ne_zero) (by rw [Multiset.add_cons, Multiset.add_cons]) d₀ hd₀
    rw [cons2_swap C (.box A) A] at dR
    have dR' : WSeqDeriv L (C ::ₘ (.box A ::ₘ Γ₂')) Δ := by
      rw [Multiset.cons_swap]; exact .tBox ht (C ::ₘ Γ₂') Δ dR
    refine ⟨C, hL, ⟨dR'⟩, varSet_craig_mono hV Set.Subset.rfl ?_⟩
    intro x hx; simp only [Form.varSetMultiset_cons, Form.varSet_box, Set.mem_union] at hx ⊢; tauto

private lemma craig_andR {n : ℕ} (ih : CraigIH Atm L n)
    {Γ₀ Γ₁ Γ₂ : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : Γ₁ ≠ 0) (hΓ : Γ₀ = Γ₁ + Γ₂)
    (d₁ : WSeqDeriv L Γ₀ (some A)) (d₂ : WSeqDeriv L Γ₀ (some B))
    (hd₁ : d₁.height < n) (hd₂ : d₂.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) (some (A.and B)) ∧
      C.varSet ⊆
        Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt (some (A.and B))) := by
  obtain ⟨C₁, ⟨dL₁⟩, hR₁, hV₁⟩ :=
    ih_cast ih h₁ (Or.inr (Option.some_ne_none A)) hΓ d₁ hd₁
  obtain ⟨C₂, ⟨dL₂⟩, hR₂, hV₂⟩ :=
    ih_cast ih h₁ (Or.inr (Option.some_ne_none B)) hΓ d₂ hd₂
  obtain ⟨dR₁⟩ := WSeqProvable.wkL C₂ hR₁
  obtain ⟨dR₂⟩ := WSeqProvable.wkL C₁ hR₂
  rw [Multiset.cons_swap C₂ C₁ Γ₂] at dR₁
  refine ⟨C₁.and C₂, ⟨.andR dL₁ dL₂⟩, ⟨.andL (.andR dR₁ dR₂)⟩, ?_⟩
  rw [Form.varSet_and]
  refine Set.union_subset ?_ ?_
  · refine varSet_craig_mono hV₁ Set.Subset.rfl (Set.union_subset_union_right _ ?_)
    simp only [Form.varSetOpt_some, Form.varSet_and]
    exact Set.subset_union_left
  · refine varSet_craig_mono hV₂ Set.Subset.rfl (Set.union_subset_union_right _ ?_)
    simp only [Form.varSetOpt_some, Form.varSet_and]
    exact Set.subset_union_right

private lemma craig_unaryM {n : ℕ} (ih : CraigIH Atm L n)
    {Γ' Γ₁ Γ₂ : Multiset (Form Atm)} {A B : Form Atm}
    {modL modR : Form Atm → Form Atm}
    (hmodL : ∀ X, (modL X).varSet = X.varSet) (hmodR : ∀ X, (modR X).varSet = X.varSet)
    (mkL : ∀ {X Y : Form Atm} (Γ₀ : Multiset (Form Atm)),
      WSeqDeriv L {X} (some Y) → WSeqDeriv L (modL X ::ₘ Γ₀) (some (.box Y)))
    (mkR : ∀ {X Y : Form Atm} (Γ₀ : Multiset (Form Atm)),
      WSeqDeriv L {X} (some Y) → WSeqDeriv L (.box X ::ₘ Γ₀) (some (modR Y)))
    (mkFull : ∀ (Γ₀ : Multiset (Form Atm)),
      WSeqDeriv L {A} (some B) → WSeqDeriv L (modL A ::ₘ Γ₀) (some (modR B)))
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ (some (modR B) : Option (Form Atm)) ≠ none)
    (hΓ : modL A ::ₘ Γ' = Γ₁ + Γ₂) (d₀ : WSeqDeriv L {A} (some B)) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) (some (modR B)) ∧
      C.varSet ⊆
        Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt (some (modR B))) := by
  rcases split_cons hΓ with ⟨Γ₁', rfl, _⟩ | ⟨Γ₂', rfl, _⟩
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := {A}) (Γ₂ := 0) ih
      (Multiset.singleton_ne_zero A) (Or.inr (Option.some_ne_none B))
      (Multiset.add_zero {A}).symm d₀ hd₀
    rw [Multiset.cons_zero] at dR
    refine ⟨.box C', ⟨mkL Γ₁' dL⟩, ⟨mkR Γ₂ dR⟩, varSet_craig_mono hV ?_ ?_⟩
    · simp only [Form.varSetMultiset_singleton, Form.varSetMultiset_cons, hmodL]
      exact Set.subset_union_left
    · simp only [Form.varSetMultiset_zero, Set.empty_union, Form.varSetOpt_some, hmodR]
      exact Set.subset_union_right
  · exact craig_of_top h₁ h₂ ⟨mkFull Γ₂' d₀⟩

private lemma craig_mDia {n : ℕ} (ih : CraigIH Atm L n) (hnc : L.hasC = false)
    {Γ' Γ₁ Γ₂ : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ (some (.dia B) : Option (Form Atm)) ≠ none)
    (hΓ : .dia A ::ₘ Γ' = Γ₁ + Γ₂) (d₀ : WSeqDeriv L {A} (some B)) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) (some (.dia B)) ∧
      C.varSet ⊆
        Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt (some (.dia B))) := by
  rcases split_cons hΓ with ⟨Γ₁', rfl, _⟩ | ⟨Γ₂', rfl, _⟩
  · obtain ⟨C', ⟨dL⟩, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := {A}) (Γ₂ := 0) ih
      (Multiset.singleton_ne_zero A) (Or.inr (Option.some_ne_none B))
      (Multiset.add_zero {A}).symm d₀ hd₀
    rw [Multiset.cons_zero] at dR
    refine ⟨.dia C', ⟨.mDia hnc Γ₁' dL⟩, ⟨.mDia hnc Γ₂ dR⟩, varSet_craig_mono hV ?_ ?_⟩
    · simp only [Form.varSetMultiset_singleton, Form.varSetMultiset_cons, Form.varSet_dia]
      exact Set.subset_union_left
    · simp only [Form.varSetMultiset_zero, Set.empty_union, Form.varSetOpt_some, Form.varSet_dia]
      exact Set.subset_union_right
  · exact craig_of_top h₁ h₂ ⟨.mDia hnc Γ₂' d₀⟩

private lemma craig_kcdRight {n : ℕ} (ih : CraigIH Atm L n) (hc : L.hasC = true)
    {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)} {A : Form Atm} {modR : Form Atm → Form Atm}
    (hmodR : ∀ X, (modR X).varSet = X.varSet)
    (mkR : ∀ (Λ₀ Γ₀ : Multiset (Form Atm)),
      WSeqDeriv L Λ₀ (some A) → WSeqDeriv L (boxMultiset Λ₀ + Γ₀) (some (modR A)))
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ (some (modR A) : Option (Form Atm)) ≠ none)
    (hΓ : boxMultiset Λ + Γ' = Γ₁ + Γ₂) (d₀ : WSeqDeriv L Λ (some A)) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) (some (modR A)) ∧
      C.varSet ⊆
        Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt (some (modR A))) := by
  obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add hΓ
  by_cases hΛ₁ : Λ₁ = 0
  · subst hΛ₁; simp only [Multiset.zero_add] at d₀
    exact craig_of_top h₁ h₂ ⟨mkR Λ₂ Γ₂' d₀⟩
  · obtain ⟨C', hL, ⟨dR⟩, hV⟩ := ih hΛ₁ (Or.inr (Option.some_ne_none A)) d₀ hd₀
    refine ⟨.box C', wSeq_box_multiset hc hΛ₁ Γ₁' hL, ?_, ?_⟩
    · have dR' := mkR (C' ::ₘ Λ₂) Γ₂' dR
      rw [boxMultiset_cons, Multiset.cons_add] at dR'
      exact ⟨dR'⟩
    · refine varSet_craig_mono hV ?_ ?_
      · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset]
        exact Set.subset_union_left
      · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset, Form.varSetOpt_some,
          hmodR]
        exact Set.union_subset_union_left _ Set.subset_union_left

private lemma craig_cdBox {n : ℕ} (ih : CraigIH Atm L n) (hc : L.hasC = true)
    (hd : L.hasD = true) {Λ Γ' Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (hΓ : boxMultiset Λ + Γ' = Γ₁ + Γ₂)
    (d₀ : WSeqDeriv L Λ none) (hd₀ : d₀.height < n) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  obtain ⟨Λ₁, Λ₂, Γ₁', Γ₂', rfl, rfl, rfl, rfl⟩ := split_boxMultiset_add hΓ
  by_cases hΛ₁ : Λ₁ = 0
  · subst hΛ₁; simp only [Multiset.zero_add] at d₀
    exact craig_of_top h₁ h₂ ⟨.cdBox hc hd Λ₂ Γ₂' Δ d₀⟩
  · by_cases hΛ₂ : Λ₂ = 0
    · subst hΛ₂; simp only [Multiset.add_zero] at d₀
      exact craig_of_none h₁ h₂ ⟨.cdBox hc hd Λ₁ Γ₁' none d₀⟩
    · obtain ⟨C', hL, ⟨dR⟩, hV⟩ := ih hΛ₁ (Or.inl hΛ₂) d₀ hd₀
      refine ⟨.box C', wSeq_box_multiset hc hΛ₁ Γ₁' hL, ?_, ?_⟩
      · have dR' := WSeqDeriv.cdBox hc hd (C' ::ₘ Λ₂) Γ₂' Δ dR
        rw [boxMultiset_cons, Multiset.cons_add] at dR'
        exact ⟨dR'⟩
      · refine varSet_craig_mono hV ?_ ?_
        · simp only [Form.varSetMultiset_add, varSetMultiset_boxMultiset]
          exact Set.subset_union_left
        · simp only [Form.varSetOpt_none, Set.union_empty, Form.varSetMultiset_add,
            varSetMultiset_boxMultiset]
          exact Set.subset_union_left.trans Set.subset_union_left

private lemma lt_of_max_succ_le_left {a b n : ℕ} (h : max a b + 1 ≤ n) : a < n := by omega

private lemma lt_of_max_succ_le_right {a b n : ℕ} (h : max a b + 1 ≤ n) : b < n := by omega

end CraigHelpers

/-! ### Sequent-Splitting Lemma and Main Craig Interpolation Theorem -/

/-- Repaired sequent-splitting Craig interpolation lemma (`lemma:craig`): for any partition
`Γ₁ + Γ₂ ⇒ Δ` with `Γ₁ ≠ 0` and `Γ₂ ≠ 0 ∨ Δ ≠ none`, there exists an interpolant `C` with
`G_{WL} ⊢ Γ₁ ⇒ C`, `G_{WL} ⊢ C, Γ₂ ⇒ Δ`, and `var(C) ⊆ var(Γ₁) ∩ var(Γ₂, Δ)`. -/
theorem wSeqProvable_craig_split {Atm : Type u} {L : ModalSystem}
    {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h₁ : Γ₁ ≠ 0) (h₂ : Γ₂ ≠ 0 ∨ Δ ≠ none) (h : WSeqProvable L (Γ₁ + Γ₂) Δ) :
    ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
      C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) := by
  obtain ⟨d⟩ := h
  suffices main : ∀ n : ℕ, ∀ {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)},
      Γ₁ ≠ 0 → (Γ₂ ≠ 0 ∨ Δ ≠ none) →
      ∀ d : WSeqDeriv L (Γ₁ + Γ₂) Δ, d.height ≤ n →
        ∃ C : Form Atm, WSeqProvable L Γ₁ (some C) ∧ WSeqProvable L (C ::ₘ Γ₂) Δ ∧
          C.varSet ⊆ Form.varSetMultiset Γ₁ ∩ (Form.varSetMultiset Γ₂ ∪ Form.varSetOpt Δ) from
    main d.height h₁ h₂ d le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ih' : CraigIH Atm L n := fun h₁' h₂' d' hd' ↦ ih d'.height hd' h₁' h₂' d' le_rfl
    intro Γ₁ Γ₂ Δ h₁ h₂ d hd
    generalize hΓ : Γ₁ + Γ₂ = Γ₀ at d
    cases d with
    | init Γ p =>
      rcases split_cons hΓ.symm with ⟨Γ₁', rfl, _⟩ | ⟨Γ₂', rfl, _⟩
      · refine ⟨.var p, ⟨.init Γ₁' p⟩, ⟨.init Γ₂ p⟩, Set.subset_inter ?_ ?_⟩
        · simp only [Form.varSetMultiset_cons]; exact Set.subset_union_left
        · simp only [Form.varSetOpt_some]; exact Set.subset_union_right
      · exact craig_of_top h₁ h₂ ⟨.init Γ₂' p⟩
    | botL Γ _ =>
      rcases split_cons hΓ.symm with ⟨Γ₁', rfl, _⟩ | ⟨Γ₂', rfl, _⟩
      · exact craig_of_bot h₁ h₂ ⟨.botL Γ₁' (some .bot)⟩
      · exact craig_of_top h₁ h₂ ⟨.botL Γ₂' Δ⟩
    | impL d₁ d₂ =>
      exact craig_impL ih' h₁ h₂ hΓ.symm d₁ d₂
        (lt_of_max_succ_le_left hd) (lt_of_max_succ_le_right hd)
    | impR d₀ =>
      rename_i Γ A B
      obtain ⟨C, hL, ⟨dR⟩, hV⟩ := ih_cast (Γ₁ := Γ₁) (Γ₂ := A ::ₘ Γ₂) ih'
        h₁ (Or.inl Multiset.cons_ne_zero) (by rw [← hΓ, Multiset.add_cons])
        d₀ (Nat.lt_of_succ_le hd)
      rw [Multiset.cons_swap C A Γ₂] at dR
      refine ⟨C, hL, ⟨.impR dR⟩, varSet_craig_mono hV Set.Subset.rfl ?_⟩
      intro x hx
      simp only [Form.varSetOpt_some, Form.varSetMultiset_cons, Form.varSet_imp,
        Set.mem_union] at hx ⊢
      tauto
    | andR d₁ d₂ =>
      exact craig_andR ih' h₁ hΓ.symm d₁ d₂
        (lt_of_max_succ_le_left hd) (lt_of_max_succ_le_right hd)
    | andL d₀ =>
      exact craig_andL ih' h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | orR₁ d₀ =>
      obtain ⟨C, hL, ⟨dR⟩, hV⟩ := ih_cast ih' h₁ (Or.inr (Option.some_ne_none _))
        hΓ.symm d₀ (Nat.lt_of_succ_le hd)
      refine ⟨C, hL, ⟨.orR₁ dR⟩,
        varSet_craig_mono hV Set.Subset.rfl (Set.union_subset_union_right _ ?_)⟩
      rw [Form.varSetOpt_some, Form.varSetOpt_some, Form.varSet_or]
      exact Set.subset_union_left
    | orR₂ d₀ =>
      obtain ⟨C, hL, ⟨dR⟩, hV⟩ := ih_cast ih' h₁ (Or.inr (Option.some_ne_none _))
        hΓ.symm d₀ (Nat.lt_of_succ_le hd)
      refine ⟨C, hL, ⟨.orR₂ dR⟩,
        varSet_craig_mono hV Set.Subset.rfl (Set.union_subset_union_right _ ?_)⟩
      rw [Form.varSetOpt_some, Form.varSetOpt_some, Form.varSet_or]
      exact Set.subset_union_right
    | orL d₁ d₂ =>
      exact craig_orL ih' h₁ h₂ hΓ.symm d₁ d₂
        (lt_of_max_succ_le_left hd) (lt_of_max_succ_le_right hd)
    | mBox hnc Γ' d₀ =>
      exact craig_unaryM ih' Form.varSet_box Form.varSet_box
        (fun Γ₀ d ↦ .mBox hnc Γ₀ d) (fun Γ₀ d ↦ .mBox hnc Γ₀ d) (fun Γ₀ d ↦ .mBox hnc Γ₀ d)
        h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | mDia hnc Γ' d₀ =>
      exact craig_mDia ih' hnc h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | dualAndM hnc Γ' _ d₀ =>
      exact craig_dualAndM ih' hnc h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | cBox hc hnn Λ Γ' d₀ =>
      exact craig_cBox ih' hc hnn h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | cDia hc hnn Λ Γ' d₀ =>
      exact craig_ckDia ih' hc (fun Λ₀ Γ₀ d ↦ .cDia hc hnn Λ₀ Γ₀ d)
        h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | dualAndC hc hnn Λ Γ' _ d₀ =>
      exact craig_dualAndC ih' hc hnn h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | kBox hc hn Λ Γ' d₀ =>
      exact craig_kcdRight ih' hc Form.varSet_box (fun Λ₀ Γ₀ d ↦ .kBox hc hn Λ₀ Γ₀ d)
        h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | kDia hc hn Λ Γ' d₀ =>
      exact craig_ckDia ih' hc (fun Λ₀ Γ₀ d ↦ .kDia hc hn Λ₀ Γ₀ d)
        h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | dualAndK hc hn Λ Γ' _ d₀ =>
      exact craig_dualAndK ih' hc hn h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | nBox hnc hn _ d₀ =>
      exact craig_of_top h₁ h₂ ⟨.nBox hnc hn Γ₂ d₀⟩
    | nDia hnc hn Γ' _ d₀ =>
      rcases split_cons hΓ.symm with ⟨Γ₁', rfl, _⟩ | ⟨Γ₂', rfl, _⟩
      · exact craig_of_none h₁ h₂ ⟨.nDia hnc hn Γ₁' none d₀⟩
      · exact craig_of_top h₁ h₂ ⟨.nDia hnc hn Γ₂' Δ d₀⟩
    | pBox hp Γ' _ d₀ =>
      rcases split_cons hΓ.symm with ⟨Γ₁', rfl, _⟩ | ⟨Γ₂', rfl, _⟩
      · exact craig_of_none h₁ h₂ ⟨.pBox hp Γ₁' none d₀⟩
      · exact craig_of_top h₁ h₂ ⟨.pBox hp Γ₂' Δ d₀⟩
    | pDia hp _ d₀ =>
      exact craig_of_top h₁ h₂ ⟨.pDia hp Γ₂ d₀⟩
    | dRule hnc hd' Γ' d₀ =>
      exact craig_unaryM ih' Form.varSet_box Form.varSet_dia
        (fun Γ₀ d ↦ .mBox hnc Γ₀ d) (fun Γ₀ d ↦ .dRule hnc hd' Γ₀ d)
        (fun Γ₀ d ↦ .dRule hnc hd' Γ₀ d)
        h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | dBox hnc hd' Γ' _ d₀ =>
      exact craig_dBox ih' hnc hd' h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | cdRule hc hd' Λ Γ' d₀ =>
      exact craig_kcdRight ih' hc Form.varSet_dia (fun Λ₀ Γ₀ d ↦ .cdRule hc hd' Λ₀ Γ₀ d)
        h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | cdBox hc hd' Λ Γ' _ d₀ =>
      exact craig_cdBox ih' hc hd' h₁ h₂ hΓ.symm d₀ (Nat.lt_of_succ_le hd)
    | tBox ht Γ' _ d₀ =>
      exact craig_tBox ih' ht h₁ hΓ.symm h₂ d₀ (Nat.lt_of_succ_le hd)
    | tDia ht _ d₀ =>
      obtain ⟨C, hL, ⟨dR⟩, hV⟩ := ih_cast ih' h₁ (Or.inr (Option.some_ne_none _))
        hΓ.symm d₀ (Nat.lt_of_succ_le hd)
      exact ⟨C, hL, ⟨.tDia ht (C ::ₘ Γ₂) dR⟩, hV⟩

/-- Every Wijesekera-style constructive modal logic `WLProvable L` enjoys Craig interpolation. -/
theorem wlProvable_craig_interpolation {Atm : Type u} (L : ModalSystem) :
    HasCraigInterpolation (Atm := Atm) L := by
  rw [hasCraigInterpolation_iff]
  intro A B hAB
  have hSeq : WSeqProvable L ({A} + (0 : Multiset (Form Atm))) (some B) := by
    simpa using wSeqProvable_singleton_some_iff.mpr hAB
  obtain ⟨C, hL, hR, hV⟩ := wSeqProvable_craig_split
    (Multiset.singleton_ne_zero A) (Or.inr (Option.some_ne_none B)) hSeq
  refine ⟨C, wSeqProvable_singleton_some_iff.mp hL,
    wSeqProvable_singleton_some_iff.mp (by simpa using hR), ?_⟩
  simpa using hV

end Papers.arxiv_2210_09937
