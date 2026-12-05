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
public import Papers.arxiv_2210_09937.ConstructiveSequent

import Papers.arxiv_2210_09937.ConstructiveSequentContraction
import Mathlib.Data.Multiset.ZeroCons

/-!
# Cut Elimination for Constructive Single-Succedent Sequent Calculi

Admissibility of the cut rule (`WSeqProvable.cut`) for all fourteen constructive single-succedent
sequent calculi `WSeqDeriv` (`arXiv:2210.09937`, Sec. 3.1, `th:cut elim`), proved by nested
induction on cut-formula complexity and derivation-height sum, together with singleton and
empty-context specializations (`cut_singleton`, `cut_zero_left`).

## Main declarations

- `Papers.arxiv_2210_09937.wSeq_absorb_box_of_tBox`: iterative `tBox` absorption of `Λ`
  into `boxMultiset Λ` when `L.hasT = true`.
- `Papers.arxiv_2210_09937.WSeqDeriv.cut`: cut admissibility taking derivations `WSeqDeriv`.
- `Papers.arxiv_2210_09937.WSeqProvable.cut`,
  `Papers.arxiv_2210_09937.WSeqProvable.cut_singleton`,
  `Papers.arxiv_2210_09937.WSeqProvable.cut_zero_left`: cut admissibility for `WSeqProvable`
  and its specializations (`th:cut elim`).

## Source correspondence

- Cut elimination theorem (`th:cut elim`, Sec. 3.1): `WSeqDeriv.cut`, `WSeqProvable.cut`.

## Formalization Notes

None for cut admissibility itself (carried out on the repaired `mBox`/`mDia` rules in
`ConstructiveSequent.lean`).
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Multiset, Classifier, and Structural Helpers -/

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
        (Multiset.mem_cons.mp ((Multiset.mem_cons.mp hx).resolve_left hxy)).resolve_left hxz
      have he := congrArg (·.erase x) h
      rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxy),
        Multiset.erase_cons_tail _ (Ne.symm hxz)] at he
      exact Or.inr (Or.inr ⟨hxt, he⟩)

private lemma multiset_cons_eq_add_box_split [DecidableEq Atm] {x : Form Atm}
    {s Λ t : Multiset (Form Atm)} (h : x ::ₘ s = boxMultiset Λ + t) :
    (x ∈ t ∧ s = boxMultiset Λ + t.erase x) ∨
      (∃ y ∈ Λ, x = .box y ∧ s = boxMultiset (Λ.erase y) + t) := by
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x s) with hxMap | hxt
  · obtain ⟨y, hy, hxy⟩ := mem_boxMultiset.mp hxMap
    have hmap : boxMultiset Λ = .box y ::ₘ boxMultiset (Λ.erase y) := by
      conv_lhs => rw [← Multiset.cons_erase hy, boxMultiset_cons]
    rw [hmap, ← hxy, Multiset.cons_add] at h
    exact Or.inr ⟨y, hy, hxy, (Multiset.cons_inj_right x).mp h⟩
  · have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxt] at he
    exact Or.inl ⟨hxt, he⟩

private lemma multiset_cons_eq_cons_add_box_split [DecidableEq Atm] {x p : Form Atm}
    {s Λ t : Multiset (Form Atm)} (h : x ::ₘ s = p ::ₘ (boxMultiset Λ + t)) :
    (x = p ∧ s = boxMultiset Λ + t) ∨
      (x ∈ t ∧ s = p ::ₘ (boxMultiset Λ + t.erase x)) ∨
      (∃ y ∈ Λ, x = .box y ∧ s = p ::ₘ (boxMultiset (Λ.erase y) + t)) := by
  by_cases hxp : x = p
  · subst hxp; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hx' : x ∈ boxMultiset Λ + t :=
      (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self x s)).resolve_left hxp
    have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxp)] at he
    rcases Multiset.mem_add.mp hx' with hxMap | hxt
    · obtain ⟨y, hy, hxy⟩ := mem_boxMultiset.mp hxMap
      have hmap : boxMultiset Λ = .box y ::ₘ boxMultiset (Λ.erase y) := by
        conv_lhs => rw [← Multiset.cons_erase hy, boxMultiset_cons]
      rw [hmap, ← hxy, Multiset.cons_add, Multiset.erase_cons_head] at he
      exact Or.inr (Or.inr ⟨y, hy, hxy, he⟩)
    · rw [Multiset.erase_add_right_pos _ hxt] at he
      exact Or.inr (Or.inl ⟨hxt, he⟩)

private lemma multiset_cons_eq_two_cons_add_box_split [DecidableEq Atm] {x p q : Form Atm}
    {s Λ t : Multiset (Form Atm)} (h : x ::ₘ s = p ::ₘ q ::ₘ (boxMultiset Λ + t)) :
    (x = p ∧ s = q ::ₘ (boxMultiset Λ + t)) ∨
      (x = q ∧ s = p ::ₘ (boxMultiset Λ + t)) ∨
      (x ∈ t ∧ s = p ::ₘ q ::ₘ (boxMultiset Λ + t.erase x)) ∨
      (∃ y ∈ Λ, x = .box y ∧ s = p ::ₘ q ::ₘ (boxMultiset (Λ.erase y) + t)) := by
  by_cases hxp : x = p
  · subst hxp; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hpΓ : p ∈ s :=
      (Multiset.mem_cons.mp (h.symm ▸ Multiset.mem_cons_self p _)).resolve_left (Ne.symm hxp)
    have h1 : x ::ₘ s.erase p = q ::ₘ (boxMultiset Λ + t) := by
      have he := congrArg (·.erase p) h
      rwa [Multiset.erase_cons_tail _ hxp, Multiset.erase_cons_head] at he
    have hce := Multiset.cons_erase hpΓ
    rcases multiset_cons_eq_cons_add_box_split h1 with
      ⟨rfl, hrest⟩ | ⟨hxt, hrest⟩ | ⟨y, hy, rfl, hrest⟩
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [← hce, hrest]
    · refine Or.inr (Or.inr (Or.inl ⟨hxt, ?_⟩))
      rw [← hce, hrest, Multiset.cons_swap p q]
    · refine Or.inr (Or.inr (Or.inr ⟨y, hy, rfl, ?_⟩))
      rw [← hce, hrest, Multiset.cons_swap p q]

private lemma mkP {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ₂ : Option (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (h : WSeqProvable L Γ₂ Δ₂) :
    WSeqProvable L Γ₁ Δ₁ := by
  subst hΓ; subst hΔ; exact h

private lemma mkD {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ₂ : Option (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : WSeqDeriv L Γ₂ Δ₂) :
    WSeqProvable L Γ₁ Δ₁ := by
  subst hΓ; subst hΔ; exact ⟨d⟩

private def reindexD {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ₂ : Option (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : WSeqDeriv L Γ₁ Δ₁) :
    Σ' d' : WSeqDeriv L Γ₂ Δ₂, d'.height = d.height := by
  subst hΓ; subst hΔ; exact ⟨d, rfl⟩

private lemma wkL_add_right {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (Γ₂ : Multiset (Form Atm)) (h : WSeqProvable L Γ Δ) :
    WSeqProvable L (Γ + Γ₂) Δ := by
  rw [Multiset.add_comm]; exact WSeqProvable.wkL_add Γ₂ h

private lemma prov_impL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {B C : Form Atm}
    (h₁ : WSeqProvable L (B.imp C ::ₘ Γ) (some B)) (h₂ : WSeqProvable L (C ::ₘ Γ) Δ) :
    WSeqProvable L (B.imp C ::ₘ Γ) Δ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨.impL d₁ d₂⟩

private lemma prov_impR {Γ : Multiset (Form Atm)} {B C : Form Atm}
    (h : WSeqProvable L (B ::ₘ Γ) (some C)) : WSeqProvable L Γ (some (B.imp C)) :=
  let ⟨d⟩ := h; ⟨.impR d⟩

private lemma prov_andR {Γ : Multiset (Form Atm)} {B C : Form Atm}
    (h₁ : WSeqProvable L Γ (some B)) (h₂ : WSeqProvable L Γ (some C)) :
    WSeqProvable L Γ (some (B.and C)) :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨.andR d₁ d₂⟩

private lemma prov_andL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {B C : Form Atm}
    (h : WSeqProvable L (B ::ₘ C ::ₘ Γ) Δ) : WSeqProvable L (B.and C ::ₘ Γ) Δ :=
  let ⟨d⟩ := h; ⟨.andL d⟩

private lemma prov_orR₁ {Γ : Multiset (Form Atm)} {B C : Form Atm}
    (h : WSeqProvable L Γ (some B)) : WSeqProvable L Γ (some (B.or C)) :=
  let ⟨d⟩ := h; ⟨.orR₁ d⟩

private lemma prov_orR₂ {Γ : Multiset (Form Atm)} {B C : Form Atm}
    (h : WSeqProvable L Γ (some C)) : WSeqProvable L Γ (some (B.or C)) :=
  let ⟨d⟩ := h; ⟨.orR₂ d⟩

private lemma prov_orL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {B C : Form Atm}
    (h₁ : WSeqProvable L (B ::ₘ Γ) Δ) (h₂ : WSeqProvable L (C ::ₘ Γ) Δ) :
    WSeqProvable L (B.or C ::ₘ Γ) Δ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨.orL d₁ d₂⟩

private lemma prov_tBox (ht : L.hasT = true) {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    {B : Form Atm} (h : WSeqProvable L (.box B ::ₘ B ::ₘ Γ) Δ) :
    WSeqProvable L (.box B ::ₘ Γ) Δ :=
  let ⟨d⟩ := h; ⟨.tBox ht Γ Δ d⟩

private lemma prov_tDia (ht : L.hasT = true) {Γ : Multiset (Form Atm)} {B : Form Atm}
    (h : WSeqProvable L Γ (some B)) : WSeqProvable L Γ (some (.dia B)) :=
  let ⟨d⟩ := h; ⟨.tDia ht Γ d⟩

private lemma multiset_cons2_swap1 {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = b ::ₘ c ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b, Multiset.cons_swap a c]

end Helpers

/-- Iterative absorption of `Λ` into `boxMultiset Λ` via `tBox` when `L.hasT = true`. -/
theorem wSeq_absorb_box_of_tBox {Atm : Type u} {L : ModalSystem} (ht : L.hasT = true)
    (Λ : Multiset (Form Atm)) {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h : WSeqProvable L (Λ + (boxMultiset Λ + Γ)) Δ) :
    WSeqProvable L (boxMultiset Λ + Γ) Δ := by
  induction Λ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons a Λ ih =>
    have h1 : WSeqProvable L (.box a ::ₘ a ::ₘ (Λ + (boxMultiset Λ + Γ))) Δ :=
      mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl h
    have h2 : WSeqProvable L (Λ + (boxMultiset Λ + (.box a ::ₘ Γ))) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (prov_tBox ht h1)
    exact mkP (by rw [boxMultiset_cons]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
      rfl (ih h2)

/-! ### Cut Elimination for Constructive Single-Succedent Calculi -/

namespace WSeqDeriv

section CutElimination

variable {Atm : Type u} {L : ModalSystem}

/-- `true` when `d` is right-principal (not one of the 12 non-principal left rules). -/
private def isRightPrincipal {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (d : WSeqDeriv L Γ Δ) : Bool := by
  cases d with
  | botL | impL | andL | orL | dualAndM | dualAndC | dualAndK
  | nDia | pBox | dBox | cdBox | tBox => exact false
  | _ => exact true

private lemma absurd_bot_right_principal {Γ₁ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    (hΔ₁ : Δ₁ = some .bot) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true) :
    False := by
  cases d₁ <;> first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma cut_imp_principal {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B C : Form Atm}
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (B.imp C).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (B.imp C)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (h₁ : WSeqProvable L (Γ₁ + Γ₂) (some B)) (q₂ : WSeqDeriv L (C ::ₘ Γ₂) Δ) :
    WSeqProvable L (Γ₁ + Γ₂) Δ := by
  cases d₁ with
  | impR p₀ =>
    cases hΔ₁
    have h₂ : WSeqProvable L ((Γ₁ + Γ₂) + Γ₁) (some C) :=
      cutC (by simp only [Form.complexity_imp]; omega) h₁ ⟨p₀⟩
    have h₃ : WSeqProvable L (((Γ₁ + Γ₂) + Γ₁) + Γ₂) Δ :=
      cutC (by simp only [Form.complexity_imp]; omega) h₂ ⟨q₂⟩
    have h₃' : WSeqProvable L ((Γ₁ + Γ₂) + (Γ₁ + Γ₂) + 0) Δ :=
      mkP (by simp only [Multiset.add_zero]; ac_rfl) rfl h₃
    simpa using WSeqProvable.ctrL_add h₃'
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma cut_and_principal {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B C : Form Atm}
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (B.and C).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (B.and C)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (B ::ₘ C ::ₘ Γ₂) Δ) :
    WSeqProvable L (Γ₁ + Γ₂) Δ := by
  cases d₁ with
  | andR p₁ p₂ =>
    cases hΔ₁
    have h₁ : WSeqProvable L (C ::ₘ (Γ₁ + Γ₂)) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (cutC (by simp only [Form.complexity_and]; omega) ⟨p₁⟩ ⟨q₀⟩)
    have h₂ : WSeqProvable L (Γ₁ + (Γ₁ + Γ₂)) Δ :=
      cutC (by simp only [Form.complexity_and]; omega) ⟨p₂⟩ h₁
    exact WSeqProvable.ctrL_add (mkP (by ac_rfl) rfl h₂)
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma cut_or_principal {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B C : Form Atm}
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (B.or C).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (B.or C)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₁ : WSeqDeriv L (B ::ₘ Γ₂) Δ) (q₂ : WSeqDeriv L (C ::ₘ Γ₂) Δ) :
    WSeqProvable L (Γ₁ + Γ₂) Δ := by
  cases d₁ with
  | orR₁ p₀ => cases hΔ₁; exact cutC (by simp only [Form.complexity_or]; omega) ⟨p₀⟩ ⟨q₁⟩
  | orR₂ p₀ => cases hΔ₁; exact cutC (by simp only [Form.complexity_or]; omega) ⟨p₀⟩ ⟨q₂⟩
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma box_decomp_hasC {Γ₁ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)} {X : Form Atm}
    (hc : L.hasC = true) (hΔ₁ : Δ₁ = some (.box X))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true) :
    ∃ Λ₁ Γ₁' : Multiset (Form Atm), Γ₁ = boxMultiset Λ₁ + Γ₁' ∧ WSeqProvable L Λ₁ (some X) := by
  cases d₁ with
  | mBox hnc₁ _ _ => rw [hnc₁] at hc; cases hc
  | nBox hnc₁ _ _ _ => rw [hnc₁] at hc; cases hc
  | cBox _ _ Λ₁ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact ⟨Y ::ₘ Λ₁, Γ₁', by rw [boxMultiset_cons, Multiset.cons_add], ⟨p₀⟩⟩
  | kBox _ _ Λ₁ Γ₁' p₀ =>
    cases hΔ₁
    exact ⟨Λ₁, Γ₁', rfl, ⟨p₀⟩⟩
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma box_decomp_hasC_not_hasN {Γ₁ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {X : Form Atm} (hc : L.hasC = true) (hnn : L.hasN = false) (hΔ₁ : Δ₁ = some (.box X))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true) :
    ∃ (Y : Form Atm) (Λ₁ Γ₁' : Multiset (Form Atm)),
      Γ₁ = .box Y ::ₘ (boxMultiset Λ₁ + Γ₁') ∧ WSeqProvable L (Y ::ₘ Λ₁) (some X) := by
  cases d₁ with
  | mBox hnc₁ _ _ => rw [hnc₁] at hc; cases hc
  | nBox hnc₁ _ _ _ => rw [hnc₁] at hc; cases hc
  | kBox _ hn₁ _ _ _ => rw [hn₁] at hnn; cases hnn
  | cBox _ _ Λ₁ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact ⟨Y, Λ₁, Γ₁', rfl, ⟨p₀⟩⟩
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma box_decomp_not_hasC {Γ₁ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {X : Form Atm} (hnc : L.hasC = false) (hΔ₁ : Δ₁ = some (.box X))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true) :
    (∃ (Y : Form Atm) (Γ₁' : Multiset (Form Atm)),
        Γ₁ = .box Y ::ₘ Γ₁' ∧ WSeqProvable L {Y} (some X)) ∨
      (L.hasN = true ∧ WSeqProvable L 0 (some X)) := by
  cases d₁ with
  | cBox hc₁ _ _ _ _ => rw [hc₁] at hnc; cases hnc
  | kBox hc₁ _ _ _ _ => rw [hc₁] at hnc; cases hnc
  | mBox _ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact Or.inl ⟨Y, Γ₁', rfl, ⟨p₀⟩⟩
  | nBox _ hn₁ _ p₀ =>
    cases hΔ₁
    exact Or.inr ⟨hn₁, ⟨p₀⟩⟩
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma cut_tBox_principal {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B : Form Atm} (ht : L.hasT = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (h₁ : WSeqProvable L (Γ₁ + (B ::ₘ Γ₂)) Δ) :
    WSeqProvable L (Γ₁ + Γ₂) Δ := by
  have h₁' : WSeqProvable L (B ::ₘ (Γ₁ + Γ₂)) Δ :=
    mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl h₁
  cases d₁ with
  | mBox _ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    have hc : WSeqProvable L (.box Y ::ₘ Y ::ₘ (Γ₁' + Γ₂)) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutC (by simp) ⟨p₀⟩ h₁')
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (prov_tBox ht hc)
  | nBox _ _ Γ₁' p₀ =>
    cases hΔ₁
    exact mkP (by simp) rfl (cutC (by simp) ⟨p₀⟩ h₁')
  | cBox _ _ Λ₁ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    have hc : WSeqProvable L (.box Y ::ₘ Y ::ₘ (Λ₁ + (boxMultiset Λ₁ + (Γ₁' + Γ₂)))) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutC (by simp) ⟨p₀⟩ h₁')
    have ht1 : WSeqProvable L (Λ₁ + (boxMultiset Λ₁ + (.box Y ::ₘ (Γ₁' + Γ₂)))) Δ :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (prov_tBox ht hc)
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (wSeq_absorb_box_of_tBox ht Λ₁ ht1)
  | kBox _ _ Λ₁ Γ₁' p₀ =>
    cases hΔ₁
    have hc : WSeqProvable L (Λ₁ + (boxMultiset Λ₁ + (Γ₁' + Γ₂))) Δ :=
      mkP (by ac_rfl) rfl (cutC (by simp) ⟨p₀⟩ h₁')
    exact mkP (by ac_rfl) rfl (wSeq_absorb_box_of_tBox ht Λ₁ hc)
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma dia_decomp_not_hasC {Γ₁ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B : Form Atm} (hnc : L.hasC = false) (hΔ₁ : Δ₁ = some (.dia B))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true) :
    (L.hasT = true ∧ WSeqProvable L Γ₁ (some B)) ∨
      (∃ (Y : Form Atm) (Γ₁' : Multiset (Form Atm)),
        Γ₁ = .dia Y ::ₘ Γ₁' ∧ WSeqProvable L {Y} (some B)) ∨
      (L.hasRuleP = true ∧ WSeqProvable L 0 (some B)) ∨
      (L.hasD = true ∧ ∃ (Y : Form Atm) (Γ₁' : Multiset (Form Atm)),
        Γ₁ = .box Y ::ₘ Γ₁' ∧ WSeqProvable L {Y} (some B)) := by
  cases d₁ with
  | cDia hc₁ _ _ _ _ => rw [hc₁] at hnc; cases hnc
  | kDia hc₁ _ _ _ _ => rw [hc₁] at hnc; cases hnc
  | cdRule hc₁ _ _ _ _ => rw [hc₁] at hnc; cases hnc
  | tDia ht₁ _ p₀ => cases hΔ₁; exact Or.inl ⟨ht₁, ⟨p₀⟩⟩
  | mDia _ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact Or.inr (Or.inl ⟨Y, Γ₁', rfl, ⟨p₀⟩⟩)
  | pDia hp₁ _ p₀ => cases hΔ₁; exact Or.inr (Or.inr (Or.inl ⟨hp₁, ⟨p₀⟩⟩))
  | dRule _ hd₁ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact Or.inr (Or.inr (Or.inr ⟨hd₁, Y, Γ₁', rfl, ⟨p₀⟩⟩))
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma dia_decomp_hasC {Γ₁ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B : Form Atm} (hc : L.hasC = true) (hΔ₁ : Δ₁ = some (.dia B))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true) :
    (L.hasT = true ∧ WSeqProvable L Γ₁ (some B)) ∨
      (∃ (Y : Form Atm) (Λ₁ Γ₁' : Multiset (Form Atm)),
        Γ₁ = .dia Y ::ₘ (boxMultiset Λ₁ + Γ₁') ∧ WSeqProvable L (Y ::ₘ Λ₁) (some B)) ∨
      (L.hasD = true ∧ ∃ (Λ₁ Γ₁' : Multiset (Form Atm)),
        Γ₁ = boxMultiset Λ₁ + Γ₁' ∧ WSeqProvable L Λ₁ (some B)) := by
  cases d₁ with
  | mDia hnc₁ _ _ => rw [hnc₁] at hc; cases hc
  | pDia hp₁ _ _ => have hnc₁ := not_hasC_of_hasRuleP hp₁; rw [hnc₁] at hc; cases hc
  | dRule hnc₁ _ _ _ => rw [hnc₁] at hc; cases hc
  | tDia ht₁ _ p₀ => cases hΔ₁; exact Or.inl ⟨ht₁, ⟨p₀⟩⟩
  | cDia _ _ Λ₁ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact Or.inr (Or.inl ⟨Y, Λ₁, Γ₁', rfl, ⟨p₀⟩⟩)
  | kDia _ _ Λ₁ Γ₁' p₀ =>
    rename_i Y _
    cases hΔ₁
    exact Or.inr (Or.inl ⟨Y, Λ₁, Γ₁', rfl, ⟨p₀⟩⟩)
  | cdRule _ hd₁ Λ₁ Γ₁' p₀ =>
    cases hΔ₁
    exact Or.inr (Or.inr ⟨hd₁, Λ₁, Γ₁', rfl, ⟨p₀⟩⟩)
  | _ => first | exact absurd hRP Bool.false_ne_true | cases hΔ₁

private lemma cut_dia_mDia_not_hasC {Γ₁ Γ₂' : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B C : Form Atm} (hnc : L.hasC = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.dia B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.dia B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B} (some C)) :
    WSeqProvable L (Γ₁ + Γ₂') (some (.dia C)) := by
  rcases dia_decomp_not_hasC hnc hΔ₁ d₁ hRP with
    ⟨ht₁, p₀⟩ | ⟨Y, Γ₁', rfl, p₀⟩ | ⟨hp₁, p₀⟩ | ⟨hd₁, Y, Γ₁', rfl, p₀⟩
  · have hc : WSeqProvable L Γ₁ (some C) := by simpa using cutC (by simp) p₀ ⟨q₀⟩
    exact wkL_add_right Γ₂' (prov_tDia ht₁ hc)
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.mDia hnc (Γ₁' + Γ₂') (by simpa using r))
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact ⟨.pDia hp₁ (Γ₁ + Γ₂') (by simpa using r)⟩
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dRule hnc hd₁ (Γ₁' + Γ₂') (by simpa using r))

private lemma cut_dia_dualAndM_not_hasC {Γ₁ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {X B : Form Atm} (hnc : L.hasC = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.dia B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.dia B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {X, B} none) :
    WSeqProvable L (Γ₁ + (.box X ::ₘ Γ₂')) Δ := by
  have q₀' : WSeqDeriv L (B ::ₘ {X}) none := by
    rw [Multiset.pair_comm] at q₀; simpa using q₀
  rcases dia_decomp_not_hasC hnc hΔ₁ d₁ hRP with
    ⟨ht₁, p₀⟩ | ⟨Y, Γ₁', rfl, p₀⟩ | ⟨hp₁, p₀⟩ | ⟨hd₁, Y, Γ₁', rfl, p₀⟩
  · have hc : WSeqProvable L (.box X ::ₘ X ::ₘ Γ₁) none :=
      WSeqProvable.wkL (.box X)
        (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutC (by simp) p₀ ⟨q₀'⟩))
    have ht : WSeqProvable L (.box X ::ₘ (Γ₁ + Γ₂')) Δ :=
      WSeqProvable.wkR Δ
        (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
          (wkL_add_right Γ₂' (prov_tBox ht₁ hc)))
    exact mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl ht
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    have r' : WSeqDeriv L {X, Y} none := by
      rw [Multiset.pair_comm]; simpa using r
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dualAndM hnc (Γ₁' + Γ₂') Δ r')
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.pBox hp₁ (Γ₁ + Γ₂') Δ (by simpa using r))
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    have r' : WSeqDeriv L {X, Y} none := by
      rw [Multiset.pair_comm]; simpa using r
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dBox hnc hd₁ (Γ₁' + Γ₂') Δ r')

private lemma cut_dia_nDia_not_hasC {Γ₁ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B : Form Atm} (hnc : L.hasC = false) (hn : L.hasN = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.dia B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.dia B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B} none) :
    WSeqProvable L (Γ₁ + Γ₂') Δ := by
  rcases dia_decomp_not_hasC hnc hΔ₁ d₁ hRP with
    ⟨_, p₀⟩ | ⟨Y, Γ₁', rfl, p₀⟩ | ⟨_, p₀⟩ | ⟨hd₁, Y, Γ₁', rfl, p₀⟩
  · have hc : WSeqProvable L Γ₁ none := by simpa using cutC (by simp) p₀ ⟨q₀⟩
    exact WSeqProvable.wkR Δ (wkL_add_right Γ₂' hc)
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.nDia hnc hn (Γ₁' + Γ₂') Δ (by simpa using r))
  · have hc : WSeqProvable L (0 : Multiset (Form Atm)) none := by
      simpa using cutC (by simp) p₀ ⟨q₀⟩
    simpa using WSeqProvable.wkR Δ (WSeqProvable.wkL_add (Γ₁ + Γ₂') hc)
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.pBox (hasRuleP_of_not_hasC_hasD hnc hd₁) (Γ₁' + Γ₂') Δ (by simpa using r))

private lemma cut_dia_ckDia_hasC {Γ₁ Λ₂ Γ₂' : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B C : Form Atm} (hc : L.hasC = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.dia B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.dia B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (B ::ₘ Λ₂) (some C))
    (mkDia : ∀ {Y : Form Atm} (Λ Γ' : Multiset (Form Atm)),
      WSeqDeriv L (Y ::ₘ Λ) (some C) →
      WSeqDeriv L (.dia Y ::ₘ (boxMultiset Λ + Γ')) (some (.dia C))) :
    WSeqProvable L (Γ₁ + (boxMultiset Λ₂ + Γ₂')) (some (.dia C)) := by
  rcases dia_decomp_hasC hc hΔ₁ d₁ hRP with
    ⟨ht₁, p₀⟩ | ⟨Y, Λ₁, Γ₁', rfl, p₀⟩ | ⟨hd₁, Λ₁, Γ₁', rfl, p₀⟩
  · have hc1 : WSeqProvable L (Γ₁ + Λ₂) (some C) :=
      mkP (by ac_rfl) rfl (cutC (by simp) p₀ ⟨q₀⟩)
    have hc0 : WSeqProvable L (Λ₂ + (boxMultiset Λ₂ + (Γ₁ + Γ₂'))) (some C) :=
      mkP (by ac_rfl) rfl (WSeqProvable.wkL_add (boxMultiset Λ₂ + Γ₂') hc1)
    exact mkP (by ac_rfl) rfl (wSeq_absorb_box_of_tBox ht₁ Λ₂ (prov_tDia ht₁ hc0))
  · obtain ⟨r⟩ := mkP (by rw [Multiset.cons_add]) rfl (cutC (by simp) p₀ ⟨q₀⟩)
    exact mkD (by rw [boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (mkDia (Λ₁ + Λ₂) (Γ₁' + Γ₂') r)
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by rw [boxMultiset_add]; ac_rfl) rfl (.cdRule hc hd₁ (Λ₁ + Λ₂) (Γ₁' + Γ₂') r)

private lemma cut_dia_dualAndC {Γ₁ Λ₂ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {X B : Form Atm} (hc : L.hasC = true) (hnn : L.hasN = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.dia B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.dia B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (X ::ₘ B ::ₘ Λ₂) none) :
    WSeqProvable L (Γ₁ + (.box X ::ₘ (boxMultiset Λ₂ + Γ₂'))) Δ := by
  have q₀' : WSeqDeriv L (B ::ₘ (X ::ₘ Λ₂)) none := by rw [Multiset.cons_swap]; exact q₀
  rcases dia_decomp_hasC hc hΔ₁ d₁ hRP with
    ⟨ht₁, p₀⟩ | ⟨Y, Λ₁, Γ₁', rfl, p₀⟩ | ⟨hd₁, Λ₁, Γ₁', rfl, p₀⟩
  · have hc0 : WSeqProvable L (.box X ::ₘ X ::ₘ (Λ₂ + (boxMultiset Λ₂ + (Γ₁ + Γ₂')))) none :=
      WSeqProvable.wkL (.box X)
        (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
          (WSeqProvable.wkL_add (boxMultiset Λ₂ + Γ₂') (cutC (by simp) p₀ ⟨q₀'⟩)))
    have ht : WSeqProvable L (Λ₂ + (boxMultiset Λ₂ + (.box X ::ₘ (Γ₁ + Γ₂')))) none :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (prov_tBox ht₁ hc0)
    exact WSeqProvable.wkR Δ
      (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (wSeq_absorb_box_of_tBox ht₁ Λ₂ ht))
  · obtain ⟨r⟩ : WSeqProvable L (X ::ₘ Y ::ₘ (Λ₁ + Λ₂)) none :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutC (by simp) p₀ ⟨q₀'⟩)
    exact mkD (by rw [boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dualAndC hc hnn (Λ₁ + Λ₂) (Γ₁' + Γ₂') Δ r)
  · obtain ⟨r⟩ : WSeqProvable L (X ::ₘ (Λ₁ + Λ₂)) none :=
      mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutC (by simp) p₀ ⟨q₀'⟩)
    exact mkD
      (by rw [boxMultiset_cons, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
      rfl (.cdBox hc hd₁ (X ::ₘ (Λ₁ + Λ₂)) (Γ₁' + Γ₂') Δ r)

private lemma cut_dia_dualAndK {Γ₁ Λ₂ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B : Form Atm} (hc : L.hasC = true) (hn : L.hasN = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.dia B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.dia B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (B ::ₘ Λ₂) none) :
    WSeqProvable L (Γ₁ + (boxMultiset Λ₂ + Γ₂')) Δ := by
  rcases dia_decomp_hasC hc hΔ₁ d₁ hRP with
    ⟨ht₁, p₀⟩ | ⟨Y, Λ₁, Γ₁', rfl, p₀⟩ | ⟨hd₁, Λ₁, Γ₁', rfl, p₀⟩
  · have hc0 : WSeqProvable L (Λ₂ + (boxMultiset Λ₂ + (Γ₁ + Γ₂'))) none :=
      mkP (by ac_rfl) rfl
        (WSeqProvable.wkL_add (boxMultiset Λ₂ + Γ₂') (cutC (by simp) p₀ ⟨q₀⟩))
    exact WSeqProvable.wkR Δ (mkP (by ac_rfl) rfl (wSeq_absorb_box_of_tBox ht₁ Λ₂ hc0))
  · obtain ⟨r⟩ := mkP (by rw [Multiset.cons_add]) rfl (cutC (by simp) p₀ ⟨q₀⟩)
    exact mkD (by rw [boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dualAndK hc hn (Λ₁ + Λ₂) (Γ₁' + Γ₂') Δ r)
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by rw [boxMultiset_add]; ac_rfl) rfl (.cdBox hc hd₁ (Λ₁ + Λ₂) (Γ₁' + Γ₂') Δ r)

private lemma cut_box_mBox {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B C : Form Atm} (hnc : L.hasC = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B} (some C)) :
    WSeqProvable L (Γ₁ + Γ₂) (some (.box C)) := by
  rcases box_decomp_not_hasC hnc hΔ₁ d₁ hRP with ⟨Y, Γ₁', rfl, p₀⟩ | ⟨hn₁, p₀⟩
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.mBox hnc (Γ₁' + Γ₂) (by simpa using r))
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact ⟨.nBox hnc hn₁ (Γ₁ + Γ₂) (by simpa using r)⟩

private lemma cut_box_dualAndM {Γ₁ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B C : Form Atm} (hnc : L.hasC = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B, C} none) :
    WSeqProvable L (Γ₁ + (.dia C ::ₘ Γ₂')) Δ := by
  have q₀' : WSeqDeriv L (B ::ₘ {C}) none := by rwa [Multiset.insert_eq_cons] at q₀
  rcases box_decomp_not_hasC hnc hΔ₁ d₁ hRP with ⟨Y, Γ₁', rfl, p₀⟩ | ⟨hn₁, p₀⟩
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    have r' : WSeqDeriv L {Y, C} none := by simpa [Multiset.insert_eq_cons] using r
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dualAndM hnc (Γ₁' + Γ₂') Δ r')
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.nDia hnc hn₁ (Γ₁ + Γ₂') Δ (by simpa using r))

private lemma cut_box_pBox {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B : Form Atm} (hp : L.hasRuleP = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B} none) :
    WSeqProvable L (Γ₁ + Γ₂) Δ := by
  rcases box_decomp_not_hasC (not_hasC_of_hasRuleP hp) hΔ₁ d₁ hRP with
    ⟨Y, Γ₁', rfl, p₀⟩ | ⟨_, p₀⟩
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.pBox hp (Γ₁' + Γ₂) Δ (by simpa using r))
  · have hc : WSeqProvable L (0 : Multiset (Form Atm)) none := by
      simpa using cutC (by simp) p₀ ⟨q₀⟩
    simpa using WSeqProvable.wkR Δ (WSeqProvable.wkL_add (Γ₁ + Γ₂) hc)

private lemma cut_box_dRule {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B C : Form Atm} (hnc : L.hasC = false) (hd : L.hasD = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B} (some C)) :
    WSeqProvable L (Γ₁ + Γ₂) (some (.dia C)) := by
  rcases box_decomp_not_hasC hnc hΔ₁ d₁ hRP with ⟨Y, Γ₁', rfl, p₀⟩ | ⟨_, p₀⟩
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dRule hnc hd (Γ₁' + Γ₂) (by simpa using r))
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀⟩
    exact ⟨.pDia (hasRuleP_of_not_hasC_hasD hnc hd) (Γ₁ + Γ₂) (by simpa using r)⟩

private lemma cut_box_dBox {Γ₁ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B C : Form Atm} (hnc : L.hasC = false) (hd : L.hasD = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L {B, C} none) :
    WSeqProvable L (Γ₁ + (.box C ::ₘ Γ₂')) Δ := by
  have q₀' : WSeqDeriv L (B ::ₘ {C}) none := by rwa [Multiset.insert_eq_cons] at q₀
  rcases box_decomp_not_hasC hnc hΔ₁ d₁ hRP with ⟨Y, Γ₁', rfl, p₀⟩ | ⟨_, p₀⟩
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    have r' : WSeqDeriv L {Y, C} none := by simpa [Multiset.insert_eq_cons] using r
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.dBox hnc hd (Γ₁' + Γ₂') Δ r')
  · obtain ⟨r⟩ := cutC (by simp) p₀ ⟨q₀'⟩
    exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (.pBox (hasRuleP_of_not_hasC_hasD hnc hd) (Γ₁ + Γ₂') Δ (by simpa using r))

private lemma cut_box_cBox {Γ₁ Λ₂ Γ₂' : Multiset (Form Atm)} {Δ₁ : Option (Form Atm)}
    {B C : Form Atm} (hc : L.hasC = true) (hnn : L.hasN = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (B ::ₘ Λ₂) (some C)) :
    WSeqProvable L (Γ₁ + (boxMultiset Λ₂ + Γ₂')) (some (.box C)) := by
  obtain ⟨Y, Λ₁, Γ₁', rfl, p₀⟩ := box_decomp_hasC_not_hasN hc hnn hΔ₁ d₁ hRP
  obtain ⟨r⟩ := mkP (by rw [Multiset.cons_add]) rfl (cutC (by simp) p₀ ⟨q₀⟩)
  exact mkD (by rw [boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
    (.cBox hc hnn (Λ₁ + Λ₂) (Γ₁' + Γ₂') r)

private lemma cut_box_dualAndC {Γ₁ Λ₂ Γ₂' : Multiset (Form Atm)} {Δ₁ Δ : Option (Form Atm)}
    {B C : Form Atm} (hc : L.hasC = true) (hnn : L.hasN = false)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box B).complexity →
      ∀ {Γ₁' Γ₂ : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂) Δ' →
        WSeqProvable L (Γ₁' + Γ₂) Δ')
    (hΔ₁ : Δ₁ = some (.box B)) (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (B ::ₘ C ::ₘ Λ₂) none) :
    WSeqProvable L (Γ₁ + (.dia C ::ₘ (boxMultiset Λ₂ + Γ₂'))) Δ := by
  obtain ⟨Y, Λ₁, Γ₁', rfl, p₀⟩ := box_decomp_hasC_not_hasN hc hnn hΔ₁ d₁ hRP
  obtain ⟨r⟩ : WSeqProvable L (Y ::ₘ C ::ₘ (Λ₁ + Λ₂)) none :=
    mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutC (by simp) p₀ ⟨q₀⟩)
  exact mkD (by rw [boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
    (.dualAndC hc hnn (Λ₁ + Λ₂) (Γ₁' + Γ₂') Δ r)

private lemma cut_box_mem_base [DecidableEq Atm] {X : Form Atm} {Γ₁ Λ : Multiset (Form Atm)}
    (Γ' : Multiset (Form Atm)) {Δ₁ Δ₀ : Option (Form Atm)} {Δ : Option (Form Atm)}
    (hc : L.hasC = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box X).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hX : X ∈ Λ) (hΔ₁ : Δ₁ = some (.box X))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L Λ Δ₀)
    (mk : ∀ Λ' Γ₀ : Multiset (Form Atm), WSeqDeriv L Λ' Δ₀ →
      WSeqDeriv L (boxMultiset Λ' + Γ₀) Δ) :
    WSeqProvable L (Γ₁ + (boxMultiset (Λ.erase X) + Γ')) Δ := by
  obtain ⟨Λ₁, Γ₁', rfl, p₁⟩ := box_decomp_hasC hc hΔ₁ d₁ hRP
  have q₀' : WSeqProvable L (X ::ₘ Λ.erase X) Δ₀ :=
    mkP (by rw [Multiset.cons_erase hX]) rfl ⟨q₀⟩
  obtain ⟨r⟩ : WSeqProvable L (Λ₁ + Λ.erase X) Δ₀ := cutC (by simp) p₁ q₀'
  exact mkD (by rw [boxMultiset_add]; ac_rfl) rfl (mk (Λ₁ + Λ.erase X) (Γ₁' + Γ') r)

private lemma cut_box_mem_cons [DecidableEq Atm] {X B : Form Atm}
    {Γ₁ Λ : Multiset (Form Atm)} (Γ' : Multiset (Form Atm))
    {Δ₁ Δ₀ : Option (Form Atm)} {Δ : Option (Form Atm)} (hc : L.hasC = true)
    (cutC : ∀ {A' : Form Atm}, A'.complexity < (Form.box X).complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (hX : X ∈ Λ) (hΔ₁ : Δ₁ = some (.box X))
    (d₁ : WSeqDeriv L Γ₁ Δ₁) (hRP : d₁.isRightPrincipal = true)
    (q₀ : WSeqDeriv L (B ::ₘ Λ) Δ₀) (H : Form Atm)
    (mk : ∀ Λ' Γ₀ : Multiset (Form Atm), WSeqDeriv L (B ::ₘ Λ') Δ₀ →
      WSeqDeriv L (H ::ₘ (boxMultiset Λ' + Γ₀)) Δ) :
    WSeqProvable L (Γ₁ + (H ::ₘ (boxMultiset (Λ.erase X) + Γ'))) Δ := by
  obtain ⟨Λ₁, Γ₁', rfl, p₁⟩ := box_decomp_hasC hc hΔ₁ d₁ hRP
  have q₀' : WSeqProvable L (X ::ₘ (B ::ₘ Λ.erase X)) Δ₀ :=
    mkP (by rw [Multiset.cons_swap X B, Multiset.cons_erase hX]) rfl ⟨q₀⟩
  obtain ⟨r⟩ : WSeqProvable L (B ::ₘ (Λ₁ + Λ.erase X)) Δ₀ :=
    mkP (by rw [Multiset.add_cons]) rfl (cutC (by simp) p₁ q₀')
  exact mkD (by rw [boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
    (mk (Λ₁ + Λ.erase X) (Γ₁' + Γ') r)

private lemma cut_right_principal {A : Form Atm} {Γ₁ Γ₂ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)}
    (cutC : ∀ {A' : Form Atm}, A'.complexity < A.complexity →
      ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
        WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
        WSeqProvable L (Γ₁' + Γ₂') Δ')
    (d₁ : WSeqDeriv L Γ₁ (some A)) (hRP : d₁.isRightPrincipal = true)
    (d₂ : WSeqDeriv L (A ::ₘ Γ₂) Δ)
    (cutH : ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)}
      (d₁' : WSeqDeriv L Γ₁' (some A)) (d₂' : WSeqDeriv L (A ::ₘ Γ₂') Δ'),
      d₁'.height + d₂'.height < d₁.height + d₂.height → WSeqProvable L (Γ₁' + Γ₂') Δ') :
    WSeqProvable L (Γ₁ + Γ₂) Δ := by
  classical
  generalize hΓ₀ : A ::ₘ Γ₂ = Γ₀ at d₂
  cases d₂ with
  | init Γ' p =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, _⟩
    · exact wkL_add_right Γ₂ ⟨d₁⟩
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.init (Γ₁ + Γ'.erase A) p)
  | botL Γ' _ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, _⟩ | ⟨_, hΓ₂, _⟩
    · exact False.elim (absurd_bot_right_principal rfl d₁ hRP)
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.botL (Γ₁ + Γ'.erase A) Δ)
  | impL q₁ q₂ =>
    rename_i Γ' B C
    simp only [height_impL] at cutH
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, hΓ'⟩
    · have h₁ := cutH d₁ q₁ (by omega)
      exact cut_imp_principal cutC rfl d₁ hRP h₁ q₂
    · obtain ⟨q₁', hq₁⟩ :=
        reindexD ((congrArg (B.imp C ::ₘ ·) hΓ').trans (Multiset.cons_swap _ A _)) rfl q₁
      obtain ⟨q₂', hq₂⟩ :=
        reindexD ((congrArg (C ::ₘ ·) hΓ').trans (Multiset.cons_swap _ A _)) rfl q₂
      have r₁ : WSeqProvable L (B.imp C ::ₘ (Γ₁ + Γ'.erase A)) (some B) :=
        mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutH d₁ q₁' (by omega))
      have r₂ : WSeqProvable L (C ::ₘ (Γ₁ + Γ'.erase A)) Δ :=
        mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutH d₁ q₂' (by omega))
      exact mkP (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (prov_impL r₁ r₂)
  | impR q₀ =>
    rename_i B C
    simp only [height_impR] at cutH
    obtain ⟨q₀', hq₀⟩ :=
      reindexD ((congrArg (B ::ₘ ·) hΓ₀.symm).trans (Multiset.cons_swap B A Γ₂)) rfl q₀
    exact prov_impR (mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
      (cutH d₁ q₀' (by omega)))
  | andR q₁ q₂ =>
    simp only [height_andR] at cutH
    obtain ⟨q₁', hq₁⟩ := reindexD hΓ₀.symm rfl q₁
    obtain ⟨q₂', hq₂⟩ := reindexD hΓ₀.symm rfl q₂
    exact prov_andR (cutH d₁ q₁' (by omega)) (cutH d₁ q₂' (by omega))
  | andL q₀ =>
    rename_i Γ' B C
    simp only [height_andL] at cutH
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, hΓ'⟩
    · exact cut_and_principal cutC rfl d₁ hRP q₀
    · obtain ⟨q₀', hq₀⟩ :=
        reindexD ((congrArg (B ::ₘ C ::ₘ ·) hΓ').trans
          (multiset_cons2_swap1 A B C (Γ'.erase A)).symm) rfl q₀
      have h₀ : WSeqProvable L (B ::ₘ C ::ₘ (Γ₁ + Γ'.erase A)) Δ :=
        mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutH d₁ q₀' (by omega))
      exact mkP (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (prov_andL h₀)
  | orR₁ q₀ =>
    simp only [height_orR₁] at cutH
    obtain ⟨q₀', hq₀⟩ := reindexD hΓ₀.symm rfl q₀
    exact prov_orR₁ (cutH d₁ q₀' (by omega))
  | orR₂ q₀ =>
    simp only [height_orR₂] at cutH
    obtain ⟨q₀', hq₀⟩ := reindexD hΓ₀.symm rfl q₀
    exact prov_orR₂ (cutH d₁ q₀' (by omega))
  | orL q₁ q₂ =>
    rename_i Γ' B C
    simp only [height_orL] at cutH
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, hΓ'⟩
    · exact cut_or_principal cutC rfl d₁ hRP q₁ q₂
    · obtain ⟨q₁', hq₁⟩ :=
        reindexD ((congrArg (B ::ₘ ·) hΓ').trans (Multiset.cons_swap B A _)) rfl q₁
      obtain ⟨q₂', hq₂⟩ :=
        reindexD ((congrArg (C ::ₘ ·) hΓ').trans (Multiset.cons_swap C A _)) rfl q₂
      have r₁ : WSeqProvable L (B ::ₘ (Γ₁ + Γ'.erase A)) Δ :=
        mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutH d₁ q₁' (by omega))
      have r₂ : WSeqProvable L (C ::ₘ (Γ₁ + Γ'.erase A)) Δ :=
        mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutH d₁ q₂' (by omega))
      exact mkP (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (prov_orL r₁ r₂)
  | mBox hnc Γ' q₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, _⟩
    · exact cut_box_mBox hnc cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.mBox hnc (Γ₁ + Γ'.erase A) q₀)
  | mDia hnc Γ' q₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, _⟩
    · exact cut_dia_mDia_not_hasC hnc cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.mDia hnc (Γ₁ + Γ'.erase A) q₀)
  | dualAndM hnc Γ' _ q₀ =>
    rcases multiset_cons_eq_two_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩
    · exact cut_box_dualAndM hnc cutC rfl d₁ hRP q₀
    · exact cut_dia_dualAndM_not_hasC hnc cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.dualAndM hnc (Γ₁ + Γ'.erase A) Δ q₀)
  | cBox hc hnn Λ Γ' q₀ =>
    rename_i B C
    rcases multiset_cons_eq_cons_add_box_split hΓ₀ with
      ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact cut_box_cBox hc hnn cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.cBox hc hnn Λ (Γ₁ + Γ'.erase A) q₀)
    · have hres := cut_box_mem_cons Γ' hc cutC hX rfl d₁ hRP q₀ (.box B)
        (fun Λ' Γ₀ d ↦ .cBox hc hnn Λ' Γ₀ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | cDia hc hnn Λ Γ' q₀ =>
    rename_i B C
    rcases multiset_cons_eq_cons_add_box_split hΓ₀ with
      ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact cut_dia_ckDia_hasC hc cutC rfl d₁ hRP q₀ (fun {Y} Λ' Γ₀ d ↦ .cDia hc hnn Λ' Γ₀ d)
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.cDia hc hnn Λ (Γ₁ + Γ'.erase A) q₀)
    · have hres := cut_box_mem_cons Γ' hc cutC hX rfl d₁ hRP q₀ (.dia B)
        (fun Λ' Γ₀ d ↦ .cDia hc hnn Λ' Γ₀ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | dualAndC hc hnn Λ Γ' _ q₀ =>
    rename_i B C
    rcases multiset_cons_eq_two_cons_add_box_split hΓ₀ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact cut_box_dualAndC hc hnn cutC rfl d₁ hRP q₀
    · exact cut_dia_dualAndC hc hnn cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.dualAndC hc hnn Λ (Γ₁ + Γ'.erase A) Δ q₀)
    · obtain ⟨Λ₁, Γ₁', rfl, p₁⟩ := box_decomp_hasC hc rfl d₁ hRP
      have q₀' : WSeqProvable L (X ::ₘ (B ::ₘ C ::ₘ Λ.erase X)) none :=
        mkP (by rw [multiset_cons2_swap1, Multiset.cons_erase hX]) rfl ⟨q₀⟩
      obtain ⟨r⟩ := mkP (by rw [Multiset.add_cons, Multiset.add_cons]) rfl (cutC (by simp) p₁ q₀')
      exact mkD (by rw [hΓ₂, boxMultiset_add]; (repeat rw [← Multiset.singleton_add]); ac_rfl)
        rfl (.dualAndC hc hnn (Λ₁ + Λ.erase X) (Γ₁' + Γ') Δ r)
  | kBox hc hn Λ Γ' q₀ =>
    rcases multiset_cons_eq_add_box_split hΓ₀ with ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact mkD (by rw [hΓ₂]; ac_rfl) rfl (.kBox hc hn Λ (Γ₁ + Γ'.erase A) q₀)
    · have hres :=
        cut_box_mem_base Γ' hc cutC hX rfl d₁ hRP q₀ (fun Λ' Γ₀ d ↦ .kBox hc hn Λ' Γ₀ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | kDia hc hn Λ Γ' q₀ =>
    rename_i B C
    rcases multiset_cons_eq_cons_add_box_split hΓ₀ with
      ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact cut_dia_ckDia_hasC hc cutC rfl d₁ hRP q₀ (fun {Y} Λ' Γ₀ d ↦ .kDia hc hn Λ' Γ₀ d)
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.kDia hc hn Λ (Γ₁ + Γ'.erase A) q₀)
    · have hres := cut_box_mem_cons Γ' hc cutC hX rfl d₁ hRP q₀ (.dia B)
        (fun Λ' Γ₀ d ↦ .kDia hc hn Λ' Γ₀ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | dualAndK hc hn Λ Γ' _ q₀ =>
    rename_i B
    rcases multiset_cons_eq_cons_add_box_split hΓ₀ with
      ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact cut_dia_dualAndK hc hn cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.dualAndK hc hn Λ (Γ₁ + Γ'.erase A) Δ q₀)
    · have hres := cut_box_mem_cons Γ' hc cutC hX rfl d₁ hRP q₀ (.dia B)
        (fun Λ' Γ₀ d ↦ .dualAndK hc hn Λ' Γ₀ Δ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | nBox hnc hn _ q₀ => exact ⟨.nBox hnc hn (Γ₁ + Γ₂) q₀⟩
  | nDia hnc hn Γ' _ q₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, _⟩
    · exact cut_dia_nDia_not_hasC hnc hn cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.nDia hnc hn (Γ₁ + Γ'.erase A) Δ q₀)
  | pBox hp Γ' _ q₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, _⟩
    · exact cut_box_pBox hp cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.pBox hp (Γ₁ + Γ'.erase A) Δ q₀)
  | pDia hp _ q₀ => exact ⟨.pDia hp (Γ₁ + Γ₂) q₀⟩
  | dRule hnc hd Γ' q₀ =>
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, _⟩
    · exact cut_box_dRule hnc hd cutC rfl d₁ hRP q₀
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.dRule hnc hd (Γ₁ + Γ'.erase A) q₀)
  | dBox hnc hd Γ' _ q₀ =>
    rename_i B C
    rcases multiset_cons_eq_two_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hΓ₂⟩
    · exact cut_box_dBox hnc hd cutC rfl d₁ hRP q₀
    · have q₀' : WSeqDeriv L {C, B} none := by rw [Multiset.pair_comm]; exact q₀
      exact cut_box_dBox hnc hd cutC rfl d₁ hRP q₀'
    · exact mkD (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (.dBox hnc hd (Γ₁ + Γ'.erase A) Δ q₀)
  | cdRule hc hd Λ Γ' q₀ =>
    rcases multiset_cons_eq_add_box_split hΓ₀ with ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact mkD (by rw [hΓ₂]; ac_rfl) rfl (.cdRule hc hd Λ (Γ₁ + Γ'.erase A) q₀)
    · have hres :=
        cut_box_mem_base Γ' hc cutC hX rfl d₁ hRP q₀ (fun Λ' Γ₀ d ↦ .cdRule hc hd Λ' Γ₀ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | cdBox hc hd Λ Γ' _ q₀ =>
    rcases multiset_cons_eq_add_box_split hΓ₀ with ⟨_, hΓ₂⟩ | ⟨X, hX, rfl, hΓ₂⟩
    · exact mkD (by rw [hΓ₂]; ac_rfl) rfl (.cdBox hc hd Λ (Γ₁ + Γ'.erase A) Δ q₀)
    · have hres := cut_box_mem_base Γ' hc cutC hX rfl d₁ hRP q₀
        (fun Λ' Γ₀ d ↦ .cdBox hc hd Λ' Γ₀ Δ d)
      exact mkP (by rw [hΓ₂]) rfl hres
  | tBox ht Γ' _ q₀ =>
    rename_i B
    simp only [height_tBox] at cutH
    rcases multiset_cons_eq_cons_split hΓ₀ with ⟨rfl, rfl⟩ | ⟨_, hΓ₂, hΓ'⟩
    · have h₁ := cutH d₁ q₀ (by omega)
      exact cut_tBox_principal ht cutC rfl d₁ hRP h₁
    · obtain ⟨q₀', hq₀⟩ :=
        reindexD ((congrArg (.box B ::ₘ B ::ₘ ·) hΓ').trans
          (multiset_cons2_swap1 A (.box B) B (Γ'.erase A)).symm) rfl q₀
      have h₀ : WSeqProvable L (.box B ::ₘ B ::ₘ (Γ₁ + Γ'.erase A)) Δ :=
        mkP (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cutH d₁ q₀' (by omega))
      exact mkP (by rw [hΓ₂]; (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
        (prov_tBox ht h₀)
  | tDia ht _ q₀ =>
    simp only [height_tDia] at cutH
    obtain ⟨q₀', hq₀⟩ := reindexD hΓ₀.symm rfl q₀
    exact prov_tDia ht (cutH d₁ q₀' (by omega))

private lemma cut_strong {Atm : Type u} {L : ModalSystem} (c : ℕ) :
    ∀ {A : Form Atm}, A.complexity = c →
      ∀ h : ℕ, ∀ {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
        (d₁ : WSeqDeriv L Γ₁ (some A)) (d₂ : WSeqDeriv L (A ::ₘ Γ₂) Δ),
        d₁.height + d₂.height ≤ h → WSeqProvable L (Γ₁ + Γ₂) Δ := by
  induction c using Nat.strong_induction_on with
  | ind c ihC =>
    intro A hAc h
    have cutC : ∀ {A' : Form Atm}, A'.complexity < A.complexity →
        ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)},
          WSeqProvable L Γ₁' (some A') → WSeqProvable L (A' ::ₘ Γ₂') Δ' →
          WSeqProvable L (Γ₁' + Γ₂') Δ' := by
      intro A' hlt Γ₁' Γ₂' Δ' ⟨p₁⟩ ⟨p₂⟩
      exact ihC A'.complexity (hAc ▸ hlt) rfl (p₁.height + p₂.height) p₁ p₂ le_rfl
    induction h using Nat.strong_induction_on with
    | ind h ihH =>
      intro Γ₁ Γ₂ Δ d₁ d₂ hd
      have cutH : ∀ {Γ₁' Γ₂' : Multiset (Form Atm)} {Δ' : Option (Form Atm)}
          (d₁' : WSeqDeriv L Γ₁' (some A)) (d₂' : WSeqDeriv L (A ::ₘ Γ₂') Δ'),
          d₁'.height + d₂'.height < d₁.height + d₂.height →
          WSeqProvable L (Γ₁' + Γ₂') Δ' :=
        fun d₁' d₂' hlt ↦ ihH (d₁'.height + d₂'.height) (lt_of_lt_of_le hlt hd) d₁' d₂' le_rfl
      by_cases hRP : d₁.isRightPrincipal = true
      · exact cut_right_principal cutC d₁ hRP d₂ cutH
      · cases d₁ with
        | botL Γ' _ => exact mkD (by rw [Multiset.cons_add]) rfl (.botL (Γ' + Γ₂) Δ)
        | impL p₁ p₂ =>
          rename_i Γ' _ _
          simp only [height_impL] at cutH
          have h₁ : WSeqProvable L (_ ::ₘ (Γ' + Γ₂)) _ :=
            mkP (by rw [Multiset.cons_add]) rfl (wkL_add_right Γ₂ ⟨p₁⟩)
          have h₂ := cutH p₂ d₂ (by omega)
          exact mkP (by rw [Multiset.cons_add]) rfl
            (prov_impL h₁ (mkP (by rw [Multiset.cons_add]) rfl h₂))
        | andL p₀ =>
          simp only [height_andL] at cutH
          have h₀ := cutH p₀ d₂ (by omega)
          exact mkP (by rw [Multiset.cons_add]) rfl
            (prov_andL (mkP (by rw [Multiset.cons_add, Multiset.cons_add]) rfl h₀))
        | orL p₁ p₂ =>
          simp only [height_orL] at cutH
          have h₁ := cutH p₁ d₂ (by omega)
          have h₂ := cutH p₂ d₂ (by omega)
          exact mkP (by rw [Multiset.cons_add]) rfl
            (prov_orL (mkP (by rw [Multiset.cons_add]) rfl h₁)
              (mkP (by rw [Multiset.cons_add]) rfl h₂))
        | dualAndM hnc Γ' _ p₀ =>
          exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
            (.dualAndM hnc (Γ' + Γ₂) Δ p₀)
        | dualAndC hc hnn Λ Γ' _ p₀ =>
          exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
            (.dualAndC hc hnn Λ (Γ' + Γ₂) Δ p₀)
        | dualAndK hc hn Λ Γ' _ p₀ =>
          exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
            (.dualAndK hc hn Λ (Γ' + Γ₂) Δ p₀)
        | nDia hnc hn Γ' _ p₀ =>
          exact mkD (by rw [Multiset.cons_add]) rfl (.nDia hnc hn (Γ' + Γ₂) Δ p₀)
        | pBox hp Γ' _ p₀ =>
          exact mkD (by rw [Multiset.cons_add]) rfl (.pBox hp (Γ' + Γ₂) Δ p₀)
        | dBox hnc hd' Γ' _ p₀ =>
          exact mkD (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl
            (.dBox hnc hd' (Γ' + Γ₂) Δ p₀)
        | cdBox hc hd' Λ Γ' _ p₀ =>
          exact mkD (by ac_rfl) rfl (.cdBox hc hd' Λ (Γ' + Γ₂) Δ p₀)
        | tBox ht Γ' _ p₀ =>
          simp only [height_tBox] at cutH
          have h₀ := cutH p₀ d₂ (by omega)
          exact mkP (by rw [Multiset.cons_add]) rfl
            (prov_tBox ht (mkP (by rw [Multiset.cons_add, Multiset.cons_add]) rfl h₀))
        | _ => exact absurd (Eq.refl true) hRP

/-- Cut admissibility (`th:cut elim`) on `WSeqDeriv`. -/
theorem cut {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (d₁ : WSeqDeriv L Γ₁ (some A)) (d₂ : WSeqDeriv L (A ::ₘ Γ₂) Δ) :
    WSeqProvable L (Γ₁ + Γ₂) Δ :=
  cut_strong A.complexity rfl (d₁.height + d₂.height) d₁ d₂ le_rfl

end CutElimination

end WSeqDeriv

namespace WSeqProvable

section Cut

variable {Atm : Type u} {L : ModalSystem}

/-- Cut admissibility (`th:cut elim`) for constructive single-succedent calculi `G_{WL}`. -/
theorem cut {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (h₁ : WSeqProvable L Γ₁ (some A)) (h₂ : WSeqProvable L (A ::ₘ Γ₂) Δ) :
    WSeqProvable L (Γ₁ + Γ₂) Δ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; WSeqDeriv.cut A d₁ d₂

/-- Cut specialization with singleton right antecedent (`{A} ⇒ Δ`). -/
theorem cut_singleton {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (h₁ : WSeqProvable L Γ (some A)) (h₂ : WSeqProvable L {A} Δ) :
    WSeqProvable L Γ Δ := by
  simpa using cut (Γ₂ := 0) A h₁ (by simpa using h₂)

/-- Cut specialization with empty left antecedent (`0 ⇒ some A`). -/
theorem cut_zero_left {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (h₁ : WSeqProvable L 0 (some A)) (h₂ : WSeqProvable L (A ::ₘ Γ) Δ) :
    WSeqProvable L Γ Δ := by
  simpa using cut A h₁ h₂

end Cut

end WSeqProvable

end Papers.arxiv_2210_09937
