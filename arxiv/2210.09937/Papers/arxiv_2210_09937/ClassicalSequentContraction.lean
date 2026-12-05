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
import Mathlib.Data.Multiset.ZeroCons

/-!
# Height-Preserving Contraction for Classical G3 Modal Sequent Calculi

Height-preserving left and right contraction admissibility (`hp_Lctr`, `hp_Rctr`) for all
fourteen classical G3-style modal sequent calculi `CSeqDeriv` (`arXiv:2210.09937`, Sec. 2).

## Main declarations

- `Papers.arxiv_2210_09937.CSeqDeriv.hp_Lctr`: height-preserving left contraction in `G_L`.
- `Papers.arxiv_2210_09937.CSeqDeriv.hp_Rctr`: height-preserving right contraction in `G_L`.

## Source correspondence

- Height-preserving admissibility of contraction for `G_L` (Sec. 2): `CSeqDeriv.hp_Lctr`,
  `CSeqDeriv.hp_Rctr`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

namespace CSeqDeriv

section Contraction

variable {Atm : Type u} {L : ModalSystem}

private lemma multiset_cons_eq_other {α : Type u} [DecidableEq α] {x y : α} {s t : Multiset α}
    (h : x ::ₘ s = y ::ₘ t) (hne : x ≠ y) :
    s = y ::ₘ t.erase x ∧ x ∈ t := by
  have hx : x ∈ y ::ₘ t := h ▸ Multiset.mem_cons_self x s
  have hxt : x ∈ t := (Multiset.mem_cons.mp hx).resolve_left hne
  have hs : (x ::ₘ s).erase x = (y ::ₘ t).erase x := congrArg (·.erase x) h
  rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ hne.symm] at hs
  exact ⟨hs, hxt⟩

private lemma multiset_two_cons_eq_add_map {x : Form Atm} {Γ Λ Γ' : Multiset (Form Atm)}
    {f : Form Atm → Form Atm} [DecidableEq Atm]
    (hf : ∀ a b, f a = f b → a = b) (h : x ::ₘ x ::ₘ Γ = Λ.map f + Γ') :
    (x ∈ Γ' ∧ x ::ₘ Γ = Λ.map f + Γ'.erase x) ∨
      (∃ y ∈ Λ, x = f y ∧ y ∈ Λ.erase y ∧
        x ::ₘ Γ = (Λ.erase y).map f + Γ') := by
  have hx1 : x ∈ Λ.map f + Γ' := h ▸ Multiset.mem_cons_self x _
  rcases Multiset.mem_add.mp hx1 with hxMap | hxΓ'
  · obtain ⟨y, hyΛ, hxy⟩ := Multiset.mem_map.mp hxMap
    have hmap : Λ.map f = f y ::ₘ (Λ.erase y).map f := by
      conv_lhs => rw [← Multiset.cons_erase hyΛ, Multiset.map_cons]
    have h_step := h
    rw [hmap, hxy, Multiset.cons_add] at h_step
    have h1 : x ::ₘ Γ = (Λ.erase y).map f + Γ' := Multiset.cons_inj_right x |>.mp h_step
    have hx2 : x ∈ (Λ.erase y).map f + Γ' := h1 ▸ Multiset.mem_cons_self x Γ
    rcases Multiset.mem_add.mp hx2 with hxMap2 | hxΓ'2
    · obtain ⟨z, hzΛ, hxz⟩ := Multiset.mem_map.mp hxMap2
      have hzy : z = y := hf z y (hxz.trans hxy.symm)
      subst hzy
      exact Or.inr ⟨z, hyΛ, hxy.symm, hzΛ, h1⟩
    · refine Or.inl ⟨hxΓ'2, ?_⟩
      have he := congrArg (·.erase x) h
      rwa [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'2] at he
  · have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'] at he
    exact Or.inl ⟨hxΓ', he⟩

private lemma multiset_cons_eq_cons_add_not_mem [DecidableEq Atm] {X y : Form Atm}
    {Γ s Γ' : Multiset (Form Atm)} (h : X ::ₘ Γ = y ::ₘ (s + Γ')) (hne : X ≠ y)
    (hns : X ∉ s) :
    X ∈ Γ' ∧ Γ = y ::ₘ (s + Γ'.erase X) := by
  obtain ⟨hs, hx⟩ := multiset_cons_eq_other h hne
  have hx' : X ∈ Γ' := (Multiset.mem_add.mp hx).resolve_left hns
  rw [Multiset.erase_add_right_pos _ hx'] at hs
  exact ⟨hx', hs⟩

private lemma multiset_cons_eq_add_map [DecidableEq Atm] {x : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} {f : Form Atm → Form Atm}
    (h : x ::ₘ Γ = Λ.map f + Γ') :
    (x ∈ Γ' ∧ Γ = Λ.map f + Γ'.erase x) ∨
      (∃ y ∈ Λ, x = f y ∧ Γ = (Λ.erase y).map f + Γ') := by
  have hx : x ∈ Λ.map f + Γ' := h ▸ Multiset.mem_cons_self x Γ
  rcases Multiset.mem_add.mp hx with hxMap | hxΓ'
  · obtain ⟨y, hyΛ, hxy⟩ := Multiset.mem_map.mp hxMap
    have hmap : Λ.map f = f y ::ₘ (Λ.erase y).map f := by
      conv_lhs => rw [← Multiset.cons_erase hyΛ, Multiset.map_cons]
    rw [hmap, hxy, Multiset.cons_add] at h
    exact Or.inr ⟨y, hyΛ, hxy.symm, (Multiset.cons_inj_right x).mp h⟩
  · have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'] at he
    exact Or.inl ⟨hxΓ', he⟩

private lemma multiset_two_cons_eq_cons {α : Type u} [DecidableEq α] {x y : α}
    {s t : Multiset α} (h : x ::ₘ x ::ₘ s = y ::ₘ t) (hne : x ≠ y) :
    x ::ₘ s = y ::ₘ t.erase x := by
  have he := congrArg (·.erase x) h
  rwa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hne)] at he

private lemma multiset_two_cons_eq_two_cons {α : Type u} [DecidableEq α] {x y z : α}
    {s t : Multiset α} (h : x ::ₘ x ::ₘ s = y ::ₘ z ::ₘ t) (hnot : ¬ (x = y ∧ x = z)) :
    x ::ₘ s = y ::ₘ z ::ₘ t.erase x := by
  by_cases hxy : x = y
  · have hxz : x ≠ z := fun hxz ↦ hnot ⟨hxy, hxz⟩
    subst hxy
    have h1 : x ::ₘ s = z ::ₘ t := (Multiset.cons_inj_right x).mp h
    obtain ⟨hs, _⟩ := multiset_cons_eq_other h1 hxz
    rw [hs]
  · by_cases hxz : x = z
    · subst hxz
      rw [Multiset.cons_swap y x t] at h
      have h1 : x ::ₘ s = y ::ₘ t := (Multiset.cons_inj_right x).mp h
      obtain ⟨hs, _⟩ := multiset_cons_eq_other h1 hxy
      rw [hs, Multiset.cons_swap]
    · have he := congrArg (·.erase x) h
      rwa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxy),
        Multiset.erase_cons_tail _ (Ne.symm hxz)] at he

private lemma multiset_two_cons_eq_cons_add_map [DecidableEq Atm] {x p : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} {f : Form Atm → Form Atm}
    (hf : ∀ a b, f a = f b → a = b) (hne : x ≠ p)
    (h : x ::ₘ x ::ₘ Γ = p ::ₘ (Λ.map f + Γ')) :
    (x ::ₘ Γ = p ::ₘ (Λ.map f + Γ'.erase x)) ∨
      (∃ y ∈ Λ, x = f y ∧ y ∈ Λ.erase y ∧
        x ::ₘ Γ = p ::ₘ ((Λ.erase y).map f + Γ')) := by
  have hp : p ∈ x ::ₘ x ::ₘ Γ := h ▸ Multiset.mem_cons_self p _
  have hpΓ : p ∈ Γ := by
    rcases Multiset.mem_cons.mp hp with rfl | hp1
    · exact absurd rfl hne
    · exact (Multiset.mem_cons.mp hp1).resolve_left hne.symm
  have he := congrArg (·.erase p) h
  rw [Multiset.erase_cons_tail _ hne, Multiset.erase_cons_tail _ hne,
    Multiset.erase_cons_head] at he
  rcases multiset_two_cons_eq_add_map hf he with ⟨_, h1⟩ | ⟨y, hy, rfl, hy', h1⟩
  · refine Or.inl ?_
    have h2 := congrArg (p ::ₘ ·) h1
    rwa [Multiset.cons_swap p x, Multiset.cons_erase hpΓ] at h2
  · refine Or.inr ⟨y, hy, rfl, hy', ?_⟩
    have h2 := congrArg (p ::ₘ ·) h1
    rwa [Multiset.cons_swap p (f y), Multiset.cons_erase hpΓ] at h2

private lemma multiset_two_cons_eq_two_cons_add_map [DecidableEq Atm] {x p q : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} {f : Form Atm → Form Atm}
    (hf : ∀ a b, f a = f b → a = b) (hpq : p ≠ q) (hqf : ∀ y, f y ≠ q)
    (h : x ::ₘ x ::ₘ Γ = p ::ₘ q ::ₘ (Λ.map f + Γ')) :
    (x ::ₘ Γ = p ::ₘ q ::ₘ (Λ.map f + Γ'.erase x)) ∨
      (∃ y ∈ Λ, x = f y ∧ y ∈ Λ.erase y ∧
        x ::ₘ Γ = p ::ₘ q ::ₘ ((Λ.erase y).map f + Γ')) ∨
      (x = p ∧ ∃ y ∈ Λ, p = f y ∧ Γ = q ::ₘ ((Λ.erase y).map f + Γ')) := by
  by_cases hxq : x = q
  · subst hxq
    have h1 : x ::ₘ Γ = p ::ₘ (Λ.map f + Γ') := by
      rw [Multiset.cons_swap p x] at h
      exact (Multiset.cons_inj_right x).mp h
    have hns : x ∉ Λ.map f := by
      intro hm; obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hm; exact hqf y hy
    obtain ⟨_, h2⟩ := multiset_cons_eq_cons_add_not_mem h1 hpq.symm hns
    exact Or.inl (by rw [h2, Multiset.cons_swap p x])
  · by_cases hxp : x = p
    · subst hxp
      have h1 : x ::ₘ Γ = q ::ₘ (Λ.map f + Γ') := (Multiset.cons_inj_right x).mp h
      obtain ⟨h2, hx⟩ := multiset_cons_eq_other h1 hxq
      rcases Multiset.mem_add.mp hx with hxMap | hxΓ'
      · obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hxMap
        have hmap : Λ.map f = f y ::ₘ (Λ.erase y).map f := by
          conv_lhs => rw [← Multiset.cons_erase hy, Multiset.map_cons]
        have he := congrArg (·.erase x) h1
        rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxq), hmap, hxy,
          Multiset.cons_add, Multiset.erase_cons_head] at he
        exact Or.inr (Or.inr ⟨rfl, y, hy, hxy.symm, he⟩)
      · rw [Multiset.erase_add_right_pos _ hxΓ'] at h2
        exact Or.inl (by rw [h2, Multiset.cons_swap x q])
    · have hpΓ : p ∈ Γ := by
        have hm : p ∈ x ::ₘ x ::ₘ Γ := h ▸ Multiset.mem_cons_self p _
        have h0 := (Multiset.mem_cons.mp hm).resolve_left (Ne.symm hxp)
        exact (Multiset.mem_cons.mp h0).resolve_left (Ne.symm hxp)
      have h1 : x ::ₘ x ::ₘ Γ.erase p = q ::ₘ (Λ.map f + Γ') := by
        have he := congrArg (·.erase p) h
        rwa [Multiset.erase_cons_tail _ hxp, Multiset.erase_cons_tail _ hxp,
          Multiset.erase_cons_head] at he
      rcases multiset_two_cons_eq_cons_add_map hf hxq h1 with h2 | ⟨y, hy, rfl, hy', h2⟩
      · refine Or.inl ?_
        have h3 := congrArg (p ::ₘ ·) h2
        rwa [Multiset.cons_swap p x, Multiset.cons_erase hpΓ] at h3
      · refine Or.inr (Or.inl ⟨y, hy, rfl, hy', ?_⟩)
        have h3 := congrArg (p ::ₘ ·) h2
        rwa [Multiset.cons_swap p (f y), Multiset.cons_erase hpΓ] at h3

private lemma multiset_two_cons_eq_cons_peel {α : Type u} [DecidableEq α] {x y : α}
    {s t : Multiset α} (h : x ::ₘ x ::ₘ s = y ::ₘ t) (hne : x ≠ y) :
    y ∈ s ∧ x ::ₘ x ::ₘ s.erase y = t ∧ x ::ₘ s = y ::ₘ (x ::ₘ s.erase y) := by
  have hy : y ∈ x ::ₘ x ::ₘ s := h ▸ Multiset.mem_cons_self y t
  have hys : y ∈ s :=
    (Multiset.mem_cons.mp ((Multiset.mem_cons.mp hy).resolve_left (Ne.symm hne))).resolve_left
      (Ne.symm hne)
  have he := congrArg (·.erase y) h
  rw [Multiset.erase_cons_tail _ hne, Multiset.erase_cons_tail _ hne,
    Multiset.erase_cons_head] at he
  refine ⟨hys, he, ?_⟩
  conv_lhs => rw [← Multiset.cons_erase hys, Multiset.cons_swap x y]

private lemma box_inj : ∀ a b : Form Atm, Form.box a = Form.box b → a = b :=
  fun _ _ h ↦ Form.box.inj h

private lemma dia_inj : ∀ a b : Form Atm, Form.dia a = Form.dia b → a = b :=
  fun _ _ h ↦ Form.dia.inj h

private lemma hasRuleP_of_not_hasC_hasD {L : ModalSystem}
    (hnc : L.hasC = false) (hd : L.hasD = true) : L.hasRuleP = true := by
  cases L <;> first | exact absurd hnc (by decide) | exact absurd hd (by decide) | decide

private lemma multiset_cons2_swap1 {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = b ::ₘ c ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b, Multiset.cons_swap a c]

private lemma multiset_cons2_swap2 {α : Type u} (a b c d : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ d ::ₘ s = c ::ₘ d ::ₘ a ::ₘ b ::ₘ s := by
  rw [multiset_cons2_swap1 b c d, multiset_cons2_swap1 a c d]

private lemma mkProvableH_L {n : ℕ} {Γ Γ' Δ : Multiset (Form Atm)}
    (hΓ : Γ = Γ') (d' : CSeqDeriv L Γ' Δ) (hd' : d'.height ≤ n) :
    CSeqProvableH L n Γ Δ := by
  subst hΓ; exact ⟨d', hd'⟩

private lemma mkProvableH_R {n : ℕ} {Γ Δ Δ' : Multiset (Form Atm)}
    (hΔ : Δ = Δ') (d' : CSeqDeriv L Γ Δ') (hd' : d'.height ≤ n) :
    CSeqProvableH L n Γ Δ := by
  subst hΔ; exact ⟨d', hd'⟩

private lemma hp_ctr_aux :
    ∀ n : ℕ, ∀ {Γ Δ : Multiset (Form Atm)} {X : Form Atm},
      (CSeqProvableH L n (X ::ₘ X ::ₘ Γ) Δ → CSeqProvableH L n (X ::ₘ Γ) Δ) ∧
      (CSeqProvableH L n Γ (X ::ₘ X ::ₘ Δ) → CSeqProvableH L n Γ (X ::ₘ Δ)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro Γ Δ X
    constructor
    · rintro ⟨d, hd⟩
      generalize hΓ₀ : X ::ₘ X ::ₘ Γ = Γ₀ at d
      cases d with
      | init Γ' Δ' p =>
        by_cases hEq : X = .var p
        · subst hEq; exact ⟨.init Γ Δ' p, le_rfl⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq) (.init (Γ'.erase X) Δ' p) le_rfl
      | botL Γ' Δ' =>
        by_cases hEq : X = .bot
        · subst hEq; exact ⟨.botL Γ Δ, le_rfl⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq) (.botL (Γ'.erase X) Δ) le_rfl
      | _ => simp at hd
    · rintro ⟨d, hd⟩
      generalize hΔ₀ : X ::ₘ X ::ₘ Δ = Δ₀ at d
      cases d with
      | init Γ' Δ' p =>
        by_cases hEq : X = .var p
        · subst hEq; exact ⟨.init Γ' Δ p, le_rfl⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq) (.init Γ' (Δ'.erase X) p) le_rfl
      | botL Γ' Δ' => exact ⟨.botL Γ' (X ::ₘ Δ), le_rfl⟩
      | _ => simp at hd
  | succ m ih =>
    intro Γ Δ X
    constructor
    · rintro ⟨d, hd⟩
      generalize hΓ₀ : X ::ₘ X ::ₘ Γ = Γ₀ at d
      cases d with
      | init Γ' Δ' p =>
        by_cases hEq : X = .var p
        · subst hEq; exact ⟨.init Γ Δ' p, Nat.zero_le _⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.init (Γ'.erase X) Δ' p) (Nat.zero_le _)
      | botL Γ' Δ' =>
        by_cases hEq : X = .bot
        · subst hEq; exact ⟨.botL Γ Δ, Nat.zero_le _⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.botL (Γ'.erase X) Δ) (Nat.zero_le _)
      | impL d₁ d₂ =>
        rename_i Γ' C D
        simp only [height_impL, Nat.add_le_add_iff_right, max_le_iff] at hd
        by_cases hEq : X = C.imp D
        · subst hEq
          have hΓ' : C.imp D ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          subst hΓ'
          have h1 := (ih (Γ := Γ) (Δ := Δ) (X := C)).2
            (hp_inv_impL ⟨d₁, hd.1⟩).1
          have h2 := (ih (Γ := Γ) (Δ := Δ) (X := D)).1
            (hp_inv_impL (mkProvableH_L (Multiset.cons_swap _ _ _) d₂ hd.2)).2
          obtain ⟨d₁', h₁'⟩ := h1; obtain ⟨d₂', h₂'⟩ := h2
          exact ⟨.impL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
          obtain ⟨d₁', h₁'⟩ := ih.1 (mkProvableH_L he1 d₁ hd.1)
          have r2 := ih.1 (mkProvableH_L (by rw [← multiset_cons2_swap1 D X X, he1]) d₂ hd.2)
          rw [Multiset.cons_swap X D] at r2
          obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L he2 (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
      | impR d₀ =>
        rename_i Δ' C D
        simp only [height_impR, Nat.add_le_add_iff_right] at hd
        have r0 := (ih (Γ := C ::ₘ Γ) (Δ := D ::ₘ Δ') (X := X)).1
          (mkProvableH_L (by rw [← multiset_cons2_swap1 C X X, hΓ₀]) d₀ hd)
        rw [Multiset.cons_swap X C] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact ⟨.impR d₀', Nat.succ_le_succ h₀'⟩
      | andR d₁ d₂ =>
        rename_i Δ' C D
        simp only [height_andR, Nat.add_le_add_iff_right, max_le_iff] at hd
        obtain ⟨d₁', h₁'⟩ := (ih.1 (by rw [hΓ₀]; exact ⟨d₁, hd.1⟩))
        obtain ⟨d₂', h₂'⟩ := (ih.1 (by rw [hΓ₀]; exact ⟨d₂, hd.2⟩))
        exact ⟨.andR d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      | andL d₀ =>
        rename_i Γ' C D
        simp only [height_andL, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = C.and D
        · subst hEq
          have hΓ' : C.and D ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          subst hΓ'
          have h0 := hp_inv_andL
            (mkProvableH_L (multiset_cons2_swap1 (C.and D) C D _) d₀ hd)
          rw [congrArg (C ::ₘ ·) (Multiset.cons_swap D C (D ::ₘ Γ))] at h0
          have hc1 := (ih (Γ := D ::ₘ D ::ₘ Γ) (Δ := Δ) (X := C)).1 h0
          rw [multiset_cons2_swap1 C D D] at hc1
          have hc2 := (ih (Γ := C ::ₘ Γ) (Δ := Δ) (X := D)).1 hc1
          rw [Multiset.cons_swap D C] at hc2
          obtain ⟨d₀', h₀'⟩ := hc2
          exact ⟨.andL d₀', Nat.succ_le_succ h₀'⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
          have r0 := ih.1 (mkProvableH_L (by rw [← multiset_cons2_swap2 C D X X, he1]) d₀ hd)
          rw [multiset_cons2_swap1 X C D] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L he2 (.andL d₀') (Nat.succ_le_succ h₀')
      | orR d₀ =>
        rename_i Δ' C D
        simp only [height_orR, Nat.add_le_add_iff_right] at hd
        obtain ⟨d₀', h₀'⟩ := (ih.1 (by rw [hΓ₀]; exact ⟨d₀, hd⟩))
        exact ⟨.orR d₀', Nat.succ_le_succ h₀'⟩
      | orL d₁ d₂ =>
        rename_i Γ' C D
        simp only [height_orL, Nat.add_le_add_iff_right, max_le_iff] at hd
        by_cases hEq : X = C.or D
        · subst hEq
          have hΓ' : C.or D ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          subst hΓ'
          have h1 := (ih.1 (hp_inv_orL (mkProvableH_L (Multiset.cons_swap _ _ _) d₁ hd.1)).1)
          have h2 := (ih.1 (hp_inv_orL (mkProvableH_L (Multiset.cons_swap _ _ _) d₂ hd.2)).2)
          obtain ⟨d₁', h₁'⟩ := h1; obtain ⟨d₂', h₂'⟩ := h2
          exact ⟨.orL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
          have r1 := ih.1 (mkProvableH_L (by rw [← multiset_cons2_swap1 C X X, he1]) d₁ hd.1)
          have r2 := ih.1 (mkProvableH_L (by rw [← multiset_cons2_swap1 D X X, he1]) d₂ hd.2)
          rw [Multiset.cons_swap X C] at r1; rw [Multiset.cons_swap X D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L he2 (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
      | mBox hnc Γ' Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .box A
        · subst hEq; exact ⟨.mBox hnc Γ Δ' d₀, hd⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.mBox hnc (Γ'.erase X) Δ' d₀) hd
      | mDia hnc Γ' Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .dia A
        · subst hEq; exact ⟨.mDia hnc Γ Δ' d₀, hd⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.mDia hnc (Γ'.erase X) Δ' d₀) hd
      | dualAndM hnc Γ' Δ' d₀ =>
        rename_i A B
        exact mkProvableH_L (multiset_two_cons_eq_two_cons hΓ₀ (by rintro ⟨rfl, h⟩; cases h))
          (.dualAndM hnc (Γ'.erase X) Δ d₀) hd
      | dualOrM hnc Γ' Δ' d₀ => exact ⟨.dualOrM hnc (X ::ₘ Γ) Δ' d₀, hd⟩
      | cBox hc hnn Γ₁ Γ' Δ₀ Δ' d₀ =>
        rename_i A B
        simp only [height_cBox, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = .box A
        · subst hEq
          have h1 : .box A ::ₘ Γ = boxMultiset Γ₁ + Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          rcases multiset_cons_eq_add_map h1 with ⟨_, hΓ'⟩ | ⟨y, hy, hyEq, hΓ'⟩
          · exact mkProvableH_L (congrArg (.box A ::ₘ ·) hΓ')
              (.cBox hc hnn Γ₁ (Γ'.erase (.box A)) Δ₀ Δ' d₀) (Nat.succ_le_succ hd)
          · have rya : y = A := (Form.box.inj hyEq).symm
            subst rya
            obtain ⟨d₀', h₀'⟩ := ih.1
              (mkProvableH_L (congrArg (y ::ₘ ·) (Multiset.cons_erase hy)) d₀ hd)
            exact mkProvableH_L (congrArg (.box y ::ₘ ·) hΓ')
              (.cBox hc hnn (Γ₁.erase y) Γ' Δ₀ Δ' d₀') (Nat.succ_le_succ h₀')
        · rcases multiset_two_cons_eq_cons_add_map box_inj hEq hΓ₀ with
            hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩
          · exact mkProvableH_L hΓ' (.cBox hc hnn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀)
              (Nat.succ_le_succ hd)
          · have r0 := ih.1 (mkProvableH_L (by
              rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
              d₀ hd)
            rw [Multiset.cons_swap y A, Multiset.cons_erase hy'] at r0
            obtain ⟨d₀', h₀'⟩ := r0
            exact mkProvableH_L hΓ' (.cBox hc hnn (Γ₁.erase y) Γ' Δ₀ Δ' d₀')
              (Nat.succ_le_succ h₀')
      | cDia hc hnn Γ₁ Γ' Δ₀ Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .dia A
        · subst hEq
          have h1 : .dia A ::ₘ Γ = boxMultiset Γ₁ + Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          rcases multiset_cons_eq_add_map h1 with ⟨_, hΓ'⟩ | ⟨y, _, hyEq, _⟩
          · exact mkProvableH_L (congrArg (.dia A ::ₘ ·) hΓ')
              (.cDia hc hnn Γ₁ (Γ'.erase (.dia A)) Δ₀ Δ' d₀) hd
          · cases hyEq
        · simp only [height_cDia, Nat.add_le_add_iff_right] at hd
          rcases multiset_two_cons_eq_cons_add_map box_inj hEq hΓ₀ with
            hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩
          · exact mkProvableH_L hΓ' (.cDia hc hnn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) (Nat.succ_le_succ hd)
          · have r0 := ih.1 (mkProvableH_L (by
              rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
              d₀ hd)
            rw [Multiset.cons_swap y A, Multiset.cons_erase hy'] at r0
            obtain ⟨d₀', h₀'⟩ := r0
            exact mkProvableH_L hΓ' (.cDia hc hnn (Γ₁.erase y) Γ' Δ₀ Δ' d₀')
              (Nat.succ_le_succ h₀')
      | dualAndC hc hnn Γ₁ Γ' Δ' d₀ =>
        rename_i A B
        simp only [height_dualAndC, Nat.add_le_add_iff_right] at hd
        rcases multiset_two_cons_eq_two_cons_add_map box_inj (by rintro ⟨⟩) (fun _ h ↦ by cases h)
            hΓ₀ with hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩ | ⟨rfl, y, hy, hyEq, hΓ'⟩
        · exact mkProvableH_L hΓ' (.dualAndC hc hnn Γ₁ (Γ'.erase X) Δ d₀) (Nat.succ_le_succ hd)
        · have r0 := ih.1 (mkProvableH_L (by
            rw [← multiset_cons2_swap2 A B y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
            d₀ hd)
          rw [multiset_cons2_swap1 y A B, Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L hΓ' (.dualAndC hc hnn (Γ₁.erase y) Γ' Δ d₀') (Nat.succ_le_succ h₀')
        · have rya : y = A := (Form.box.inj hyEq).symm
          subst rya
          have hPre : y ::ₘ y ::ₘ (B ::ₘ Γ₁.erase y) = y ::ₘ B ::ₘ Γ₁ :=
            (congrArg (y ::ₘ ·) (Multiset.cons_swap y B (Γ₁.erase y))).trans
              (congrArg (y ::ₘ B ::ₘ ·) (Multiset.cons_erase hy))
          obtain ⟨d₀', h₀'⟩ := (ih (Γ := B ::ₘ Γ₁.erase y) (Δ := 0) (X := y)).1
            (mkProvableH_L hPre d₀ hd)
          exact mkProvableH_L (congrArg (.box y ::ₘ ·) hΓ')
            (.dualAndC hc hnn (Γ₁.erase y) Γ' Δ d₀') (Nat.succ_le_succ h₀')
      | dualOrC hc hnn Γ' Δ₀ Δ' d₀ => exact ⟨.dualOrC hc hnn (X ::ₘ Γ) Δ₀ Δ' d₀, hd⟩
      | kBox hc hn Γ₁ Γ' Δ₀ Δ' d₀ =>
        simp only [height_kBox, Nat.add_le_add_iff_right] at hd
        rcases multiset_two_cons_eq_add_map box_inj hΓ₀ with
          ⟨_, hΓ'⟩ | ⟨y, hy, rfl, hy', hΓ'⟩
        · exact mkProvableH_L hΓ' (.kBox hc hn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) (Nat.succ_le_succ hd)
        · have r0 := ih.1 (mkProvableH_L (by
            rw [Multiset.cons_erase hy', Multiset.cons_erase hy]) d₀ hd)
          rw [Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L hΓ' (.kBox hc hn (Γ₁.erase y) Γ' Δ₀ Δ' d₀') (Nat.succ_le_succ h₀')
      | kDia hc hn Γ₁ Γ' Δ₀ Δ' d₀ =>
        rename_i A
        by_cases hEq : X = .dia A
        · subst hEq
          have h1 : .dia A ::ₘ Γ = boxMultiset Γ₁ + Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          rcases multiset_cons_eq_add_map h1 with ⟨_, hΓ'⟩ | ⟨y, _, hyEq, _⟩
          · exact mkProvableH_L (congrArg (.dia A ::ₘ ·) hΓ')
              (.kDia hc hn Γ₁ (Γ'.erase (.dia A)) Δ₀ Δ' d₀) hd
          · cases hyEq
        · simp only [height_kDia, Nat.add_le_add_iff_right] at hd
          rcases multiset_two_cons_eq_cons_add_map box_inj hEq hΓ₀ with
            hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩
          · exact mkProvableH_L hΓ' (.kDia hc hn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) (Nat.succ_le_succ hd)
          · have r0 := ih.1 (mkProvableH_L (by
              rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
              d₀ hd)
            rw [Multiset.cons_swap y A, Multiset.cons_erase hy'] at r0
            obtain ⟨d₀', h₀'⟩ := r0
            exact mkProvableH_L hΓ' (.kDia hc hn (Γ₁.erase y) Γ' Δ₀ Δ' d₀')
              (Nat.succ_le_succ h₀')
      | nBox hnc hn Γ' Δ' d₀ => exact ⟨.nBox hnc hn (X ::ₘ Γ) Δ' d₀, hd⟩
      | nDia hnc hn Γ' Δ' d₀ =>
        rename_i A
        by_cases hEq : X = .dia A
        · subst hEq; exact ⟨.nDia hnc hn Γ Δ d₀, hd⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.nDia hnc hn (Γ'.erase X) Δ d₀) hd
      | pBox hp Γ' Δ' d₀ =>
        rename_i A
        by_cases hEq : X = .box A
        · subst hEq; exact ⟨.pBox hp Γ Δ d₀, hd⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.pBox hp (Γ'.erase X) Δ d₀) hd
      | pDia hp Γ' Δ' d₀ => exact ⟨.pDia hp (X ::ₘ Γ) Δ' d₀, hd⟩
      | dRule hnc hd' Γ' Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .box A
        · subst hEq; exact ⟨.dRule hnc hd' Γ Δ' d₀, hd⟩
        · exact mkProvableH_L (multiset_two_cons_eq_cons hΓ₀ hEq)
            (.dRule hnc hd' (Γ'.erase X) Δ' d₀) hd
      | dBox hnc hd' Γ' Δ' d₀ =>
        rename_i A B
        simp only [height_dBox, Nat.add_le_add_iff_right] at hd
        by_cases hAnd : X = .box A ∧ X = .box B
        · obtain ⟨rfl, hAB⟩ := hAnd
          have rba : B = A := Form.box.inj hAB.symm
          subst rba
          obtain ⟨d₀', h₀'⟩ := ih.1 ⟨d₀, hd⟩
          exact ⟨.pBox (hasRuleP_of_not_hasC_hasD hnc hd') Γ Δ d₀', Nat.succ_le_succ h₀'⟩
        · exact mkProvableH_L (multiset_two_cons_eq_two_cons hΓ₀ hAnd)
            (.dBox hnc hd' (Γ'.erase X) Δ d₀) (Nat.succ_le_succ hd)
      | dDia hnc hd' Γ' Δ' d₀ => exact ⟨.dDia hnc hd' (X ::ₘ Γ) Δ' d₀, hd⟩
      | cdRule hc hd' Γ₁ Γ' Δ₀ Δ' d₀ =>
        simp only [height_cdRule, Nat.add_le_add_iff_right] at hd
        rcases multiset_two_cons_eq_add_map box_inj hΓ₀ with
          ⟨_, hΓ'⟩ | ⟨y, hy, rfl, hy', hΓ'⟩
        · exact mkProvableH_L hΓ' (.cdRule hc hd' Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) (Nat.succ_le_succ hd)
        · have r0 := ih.1 (mkProvableH_L (by
            rw [Multiset.cons_erase hy', Multiset.cons_erase hy]) d₀ hd)
          rw [Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L hΓ' (.cdRule hc hd' (Γ₁.erase y) Γ' Δ₀ Δ' d₀')
            (Nat.succ_le_succ h₀')
      | tBox ht Γ' Δ₀ d₀ =>
        rename_i A
        simp only [height_tBox, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = .box A
        · subst hEq
          have hΓ' : Form.box A ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
          subst hΓ'
          obtain ⟨d₀', h₀'⟩ := ih.1
            (mkProvableH_L (congrArg (Form.box A ::ₘ ·) (Multiset.cons_swap (Form.box A) A Γ))
              d₀ hd)
          exact ⟨.tBox ht Γ Δ d₀', Nat.succ_le_succ h₀'⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
          have r0 := ih.1 (mkProvableH_L (by
            rw [← multiset_cons2_swap2 (.box A) A X X, he1]) d₀ hd)
          rw [multiset_cons2_swap1 X (.box A) A] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L he2 (.tBox ht (X ::ₘ Γ.erase (.box A)) Δ d₀')
            (Nat.succ_le_succ h₀')
      | tDia ht Γ₀' Δ' d₀ =>
        simp only [height_tDia, Nat.add_le_add_iff_right] at hd
        obtain ⟨d₀', h₀'⟩ := ih.1 (by rw [hΓ₀]; exact ⟨d₀, hd⟩)
        exact ⟨.tDia ht (X ::ₘ Γ) Δ' d₀', Nat.succ_le_succ h₀'⟩
    · rintro ⟨d, hd⟩
      generalize hΔ₀ : X ::ₘ X ::ₘ Δ = Δ₀ at d
      cases d with
      | init Γ' Δ' p =>
        by_cases hEq : X = .var p
        · subst hEq; exact ⟨.init Γ' Δ p, Nat.zero_le _⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq)
            (.init Γ' (Δ'.erase X) p) (Nat.zero_le _)
      | botL Γ' Δ' => exact ⟨.botL Γ' (X ::ₘ Δ), Nat.zero_le _⟩
      | impL d₁ d₂ =>
        rename_i Γ' C D
        simp only [height_impL, Nat.add_le_add_iff_right, max_le_iff] at hd
        have r1 := ih.2 (mkProvableH_R (by rw [← multiset_cons2_swap1 C X X, hΔ₀]) d₁ hd.1)
        rw [Multiset.cons_swap X C] at r1
        obtain ⟨d₁', h₁'⟩ := r1
        obtain ⟨d₂', h₂'⟩ := ih.2 (by rw [hΔ₀]; exact ⟨d₂, hd.2⟩)
        exact ⟨.impL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      | impR d₀ =>
        rename_i Δ' C D
        simp only [height_impR, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = C.imp D
        · subst hEq
          have hΔ' : C.imp D ::ₘ Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          subst hΔ'
          have h0 := hp_inv_impR (mkProvableH_R (Multiset.cons_swap _ _ _) d₀ hd)
          have hc1 := (ih (Γ := Γ) (Δ := D ::ₘ D ::ₘ Δ) (X := C)).1 h0
          have hc2 := (ih (Γ := C ::ₘ Γ) (Δ := Δ) (X := D)).2 hc1
          obtain ⟨d₀', h₀'⟩ := hc2
          exact ⟨.impR d₀', Nat.succ_le_succ h₀'⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΔ₀ hEq
          have r0 := ih.2 (mkProvableH_R (by rw [← multiset_cons2_swap1 D X X, he1]) d₀ hd)
          rw [Multiset.cons_swap X D] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R he2 (.impR d₀') (Nat.succ_le_succ h₀')
      | andR d₁ d₂ =>
        rename_i Δ' C D
        simp only [height_andR, Nat.add_le_add_iff_right, max_le_iff] at hd
        by_cases hEq : X = C.and D
        · subst hEq
          have hΔ' : C.and D ::ₘ Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          subst hΔ'
          have h1 := ih.2 (hp_inv_andR (mkProvableH_R (Multiset.cons_swap _ _ _) d₁ hd.1)).1
          have h2 := ih.2 (hp_inv_andR (mkProvableH_R (Multiset.cons_swap _ _ _) d₂ hd.2)).2
          obtain ⟨d₁', h₁'⟩ := h1; obtain ⟨d₂', h₂'⟩ := h2
          exact ⟨.andR d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΔ₀ hEq
          have r1 := ih.2 (mkProvableH_R (by rw [← multiset_cons2_swap1 C X X, he1]) d₁ hd.1)
          have r2 := ih.2 (mkProvableH_R (by rw [← multiset_cons2_swap1 D X X, he1]) d₂ hd.2)
          rw [Multiset.cons_swap X C] at r1; rw [Multiset.cons_swap X D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_R he2 (.andR d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
      | andL d₀ =>
        rename_i Γ' C D
        simp only [height_andL, Nat.add_le_add_iff_right] at hd
        obtain ⟨d₀', h₀'⟩ := ih.2 (by rw [hΔ₀]; exact ⟨d₀, hd⟩)
        exact ⟨.andL d₀', Nat.succ_le_succ h₀'⟩
      | orR d₀ =>
        rename_i Δ' C D
        simp only [height_orR, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = C.or D
        · subst hEq
          have hΔ' : C.or D ::ₘ Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          subst hΔ'
          have h0 := hp_inv_orR (mkProvableH_R (multiset_cons2_swap1 (C.or D) C D _) d₀ hd)
          rw [congrArg (C ::ₘ ·) (Multiset.cons_swap D C (D ::ₘ Δ))] at h0
          have hc1 := (ih (Γ := Γ) (Δ := D ::ₘ D ::ₘ Δ) (X := C)).2 h0
          rw [multiset_cons2_swap1 C D D] at hc1
          have hc2 := (ih (Γ := Γ) (Δ := C ::ₘ Δ) (X := D)).2 hc1
          rw [Multiset.cons_swap D C] at hc2
          obtain ⟨d₀', h₀'⟩ := hc2
          exact ⟨.orR d₀', Nat.succ_le_succ h₀'⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΔ₀ hEq
          have r0 := ih.2 (mkProvableH_R (by rw [← multiset_cons2_swap2 C D X X, he1]) d₀ hd)
          rw [multiset_cons2_swap1 X C D] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R he2 (.orR d₀') (Nat.succ_le_succ h₀')
      | orL d₁ d₂ =>
        rename_i Γ' C D
        simp only [height_orL, Nat.add_le_add_iff_right, max_le_iff] at hd
        obtain ⟨d₁', h₁'⟩ := ih.2 (by rw [hΔ₀]; exact ⟨d₁, hd.1⟩)
        obtain ⟨d₂', h₂'⟩ := ih.2 (by rw [hΔ₀]; exact ⟨d₂, hd.2⟩)
        exact ⟨.orL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      | mBox hnc Γ' Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .box B
        · subst hEq; exact ⟨.mBox hnc Γ' Δ d₀, hd⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq)
            (.mBox hnc Γ' (Δ'.erase X) d₀) hd
      | mDia hnc Γ' Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .dia B
        · subst hEq; exact ⟨.mDia hnc Γ' Δ d₀, hd⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq)
            (.mDia hnc Γ' (Δ'.erase X) d₀) hd
      | dualAndM hnc Γ' Δ' d₀ => exact ⟨.dualAndM hnc Γ' (X ::ₘ Δ) d₀, hd⟩
      | dualOrM hnc Γ' Δ' d₀ =>
        exact mkProvableH_R (multiset_two_cons_eq_two_cons hΔ₀ (by rintro ⟨rfl, h⟩; cases h))
          (.dualOrM hnc Γ (Δ'.erase X) d₀) hd
      | cBox hc hnn Γ₁ Γ' Δ₀ Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .box B
        · subst hEq
          have h1 : .box B ::ₘ Δ = diaMultiset Δ₀ + Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          rcases multiset_cons_eq_add_map h1 with ⟨_, hΔ'⟩ | ⟨y, _, hyEq, _⟩
          · exact mkProvableH_R (congrArg (.box B ::ₘ ·) hΔ')
              (.cBox hc hnn Γ₁ Γ' Δ₀ (Δ'.erase (.box B)) d₀) hd
          · cases hyEq
        · simp only [height_cBox, Nat.add_le_add_iff_right] at hd
          rcases multiset_two_cons_eq_cons_add_map dia_inj hEq hΔ₀ with
            hΔ' | ⟨y, hy, rfl, hy', hΔ'⟩
          · exact mkProvableH_R hΔ' (.cBox hc hnn Γ₁ Γ' Δ₀ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
          · have r0 := ih.2 (mkProvableH_R (by
              rw [← multiset_cons2_swap1 B y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
              d₀ hd)
            rw [Multiset.cons_swap y B, Multiset.cons_erase hy'] at r0
            obtain ⟨d₀', h₀'⟩ := r0
            exact mkProvableH_R hΔ' (.cBox hc hnn Γ₁ Γ' (Δ₀.erase y) Δ' d₀')
              (Nat.succ_le_succ h₀')
      | cDia hc hnn Γ₁ Γ' Δ₀ Δ' d₀ =>
        rename_i A B
        simp only [height_cDia, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = .dia B
        · subst hEq
          have h1 : .dia B ::ₘ Δ = diaMultiset Δ₀ + Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          rcases multiset_cons_eq_add_map h1 with ⟨_, hΔ'⟩ | ⟨y, hy, hyEq, hΔ'⟩
          · exact mkProvableH_R (congrArg (.dia B ::ₘ ·) hΔ')
              (.cDia hc hnn Γ₁ Γ' Δ₀ (Δ'.erase (.dia B)) d₀) (Nat.succ_le_succ hd)
          · have rya : y = B := (Form.dia.inj hyEq).symm
            subst rya
            obtain ⟨d₀', h₀'⟩ := ih.2
              (mkProvableH_R (congrArg (y ::ₘ ·) (Multiset.cons_erase hy)) d₀ hd)
            exact mkProvableH_R (congrArg (.dia y ::ₘ ·) hΔ')
              (.cDia hc hnn Γ₁ Γ' (Δ₀.erase y) Δ' d₀') (Nat.succ_le_succ h₀')
        · rcases multiset_two_cons_eq_cons_add_map dia_inj hEq hΔ₀ with
            hΔ' | ⟨y, hy, rfl, hy', hΔ'⟩
          · exact mkProvableH_R hΔ' (.cDia hc hnn Γ₁ Γ' Δ₀ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
          · have r0 := ih.2 (mkProvableH_R (by
              rw [← multiset_cons2_swap1 B y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
              d₀ hd)
            rw [Multiset.cons_swap y B, Multiset.cons_erase hy'] at r0
            obtain ⟨d₀', h₀'⟩ := r0
            exact mkProvableH_R hΔ' (.cDia hc hnn Γ₁ Γ' (Δ₀.erase y) Δ' d₀')
              (Nat.succ_le_succ h₀')
      | dualAndC hc hnn Γ₁ Γ' Δ' d₀ => exact ⟨.dualAndC hc hnn Γ₁ Γ' (X ::ₘ Δ) d₀, hd⟩
      | dualOrC hc hnn Γ' Δ₀ Δ' d₀ =>
        rename_i A B
        simp only [height_dualOrC, Nat.add_le_add_iff_right] at hd
        have hΔ₀' : X ::ₘ X ::ₘ Δ = Form.dia B ::ₘ Form.box A ::ₘ (diaMultiset Δ₀ + Δ') := by
          rw [Multiset.cons_swap (Form.dia B) (Form.box A)]; exact hΔ₀
        rcases multiset_two_cons_eq_two_cons_add_map dia_inj (by rintro ⟨⟩) (fun _ h ↦ by cases h)
            hΔ₀' with hΔ' | ⟨y, hy, rfl, hy', hΔ'⟩ | ⟨rfl, y, hy, hyEq, hΔ'⟩
        · exact mkProvableH_R (hΔ'.trans (Multiset.cons_swap (Form.dia B) (Form.box A) _))
            (.dualOrC hc hnn Γ Δ₀ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
        · have r0 := ih.2 (mkProvableH_R (by
            rw [← multiset_cons2_swap2 A B y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
            d₀ hd)
          rw [multiset_cons2_swap1 y A B, Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (hΔ'.trans (Multiset.cons_swap (Form.dia B) (Form.box A) _))
            (.dualOrC hc hnn Γ (Δ₀.erase y) Δ' d₀') (Nat.succ_le_succ h₀')
        · have rya : y = B := (Form.dia.inj hyEq).symm
          subst rya
          have r0 := ih.2 (mkProvableH_R (by
            rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy]) d₀ hd)
          rw [Multiset.cons_swap y A] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R
            ((congrArg (Form.dia y ::ₘ ·) hΔ').trans
              (Multiset.cons_swap (Form.dia y) (Form.box A) _))
            (.dualOrC hc hnn Γ (Δ₀.erase y) Δ' d₀') (Nat.succ_le_succ h₀')
      | kBox hc hn Γ₁ Γ' Δ₀ Δ' d₀ =>
        rename_i A
        by_cases hEq : X = .box A
        · subst hEq
          have h1 : .box A ::ₘ Δ = diaMultiset Δ₀ + Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          rcases multiset_cons_eq_add_map h1 with ⟨_, hΔ'⟩ | ⟨y, _, hyEq, _⟩
          · exact mkProvableH_R (congrArg (.box A ::ₘ ·) hΔ')
              (.kBox hc hn Γ₁ Γ' Δ₀ (Δ'.erase (.box A)) d₀) hd
          · cases hyEq
        · simp only [height_kBox, Nat.add_le_add_iff_right] at hd
          rcases multiset_two_cons_eq_cons_add_map dia_inj hEq hΔ₀ with
            hΔ' | ⟨y, hy, rfl, hy', hΔ'⟩
          · exact mkProvableH_R hΔ' (.kBox hc hn Γ₁ Γ' Δ₀ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
          · have r0 := ih.2 (mkProvableH_R (by
              rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
              d₀ hd)
            rw [Multiset.cons_swap y A, Multiset.cons_erase hy'] at r0
            obtain ⟨d₀', h₀'⟩ := r0
            exact mkProvableH_R hΔ' (.kBox hc hn Γ₁ Γ' (Δ₀.erase y) Δ' d₀') (Nat.succ_le_succ h₀')
      | kDia hc hn Γ₁ Γ' Δ₀ Δ' d₀ =>
        simp only [height_kDia, Nat.add_le_add_iff_right] at hd
        rcases multiset_two_cons_eq_add_map dia_inj hΔ₀ with
          ⟨_, hΔ'⟩ | ⟨y, hy, rfl, hy', hΔ'⟩
        · exact mkProvableH_R hΔ' (.kDia hc hn Γ₁ Γ' Δ₀ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
        · have r0 := ih.2 (mkProvableH_R (by
            rw [Multiset.cons_erase hy', Multiset.cons_erase hy]) d₀ hd)
          rw [Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R hΔ' (.kDia hc hn Γ₁ Γ' (Δ₀.erase y) Δ' d₀') (Nat.succ_le_succ h₀')
      | nBox hnc hn Γ' Δ' d₀ =>
        rename_i A
        by_cases hEq : X = .box A
        · subst hEq; exact ⟨.nBox hnc hn Γ Δ d₀, hd⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq)
            (.nBox hnc hn Γ (Δ'.erase X) d₀) hd
      | nDia hnc hn Γ' Δ' d₀ => exact ⟨.nDia hnc hn Γ' (X ::ₘ Δ) d₀, hd⟩
      | pBox hp Γ' Δ' d₀ => exact ⟨.pBox hp Γ' (X ::ₘ Δ) d₀, hd⟩
      | pDia hp Γ' Δ' d₀ =>
        rename_i A
        by_cases hEq : X = .dia A
        · subst hEq; exact ⟨.pDia hp Γ Δ d₀, hd⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq)
            (.pDia hp Γ (Δ'.erase X) d₀) hd
      | dRule hnc hd' Γ' Δ' d₀ =>
        rename_i A B
        by_cases hEq : X = .dia B
        · subst hEq; exact ⟨.dRule hnc hd' Γ' Δ d₀, hd⟩
        · exact mkProvableH_R (multiset_two_cons_eq_cons hΔ₀ hEq)
            (.dRule hnc hd' Γ' (Δ'.erase X) d₀) hd
      | dBox hnc hd' Γ' Δ' d₀ => exact ⟨.dBox hnc hd' Γ' (X ::ₘ Δ) d₀, hd⟩
      | dDia hnc hd' Γ' Δ' d₀ =>
        rename_i A B
        simp only [height_dDia, Nat.add_le_add_iff_right] at hd
        by_cases hAnd : X = .dia A ∧ X = .dia B
        · obtain ⟨rfl, hAB⟩ := hAnd
          have rba : B = A := Form.dia.inj hAB.symm
          subst rba
          obtain ⟨d₀', h₀'⟩ := ih.2 ⟨d₀, hd⟩
          exact ⟨.pDia (hasRuleP_of_not_hasC_hasD hnc hd') Γ Δ d₀', Nat.succ_le_succ h₀'⟩
        · exact mkProvableH_R (multiset_two_cons_eq_two_cons hΔ₀ hAnd)
            (.dDia hnc hd' Γ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
      | cdRule hc hd' Γ₁ Γ' Δ₀ Δ' d₀ =>
        simp only [height_cdRule, Nat.add_le_add_iff_right] at hd
        rcases multiset_two_cons_eq_add_map dia_inj hΔ₀ with
          ⟨_, hΔ'⟩ | ⟨y, hy, rfl, hy', hΔ'⟩
        · exact mkProvableH_R hΔ' (.cdRule hc hd' Γ₁ Γ' Δ₀ (Δ'.erase X) d₀) (Nat.succ_le_succ hd)
        · have r0 := ih.2 (mkProvableH_R (by
            rw [Multiset.cons_erase hy', Multiset.cons_erase hy]) d₀ hd)
          rw [Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R hΔ' (.cdRule hc hd' Γ₁ Γ' (Δ₀.erase y) Δ' d₀')
            (Nat.succ_le_succ h₀')
      | tBox ht Γ' Δ₀' d₀ =>
        simp only [height_tBox, Nat.add_le_add_iff_right] at hd
        obtain ⟨d₀', h₀'⟩ := ih.2 (by rw [hΔ₀]; exact ⟨d₀, hd⟩)
        exact ⟨.tBox ht Γ' (X ::ₘ Δ) d₀', Nat.succ_le_succ h₀'⟩
      | tDia ht Γ₀' Δ' d₀ =>
        rename_i A
        simp only [height_tDia, Nat.add_le_add_iff_right] at hd
        by_cases hEq : X = .dia A
        · subst hEq
          have hΔ' : Form.dia A ::ₘ Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
          subst hΔ'
          obtain ⟨d₀', h₀'⟩ := ih.2
            (mkProvableH_R (congrArg (Form.dia A ::ₘ ·) (Multiset.cons_swap (Form.dia A) A Δ))
              d₀ hd)
          exact ⟨.tDia ht Γ Δ d₀', Nat.succ_le_succ h₀'⟩
        · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΔ₀ hEq
          have r0 := ih.2 (mkProvableH_R (by
            rw [← multiset_cons2_swap2 (.dia A) A X X, he1]) d₀ hd)
          rw [multiset_cons2_swap1 X (.dia A) A] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R he2 (.tDia ht Γ (X ::ₘ Δ.erase (.dia A)) d₀')
            (Nat.succ_le_succ h₀')

/-- Height-preserving left contraction (`G_L`). -/
theorem hp_Lctr {n : ℕ} {Γ Δ : Multiset (Form Atm)} {X : Form Atm}
    (h : CSeqProvableH L n (X ::ₘ X ::ₘ Γ) Δ) : CSeqProvableH L n (X ::ₘ Γ) Δ :=
  (@hp_ctr_aux Atm L n Γ Δ X).1 h

/-- Height-preserving right contraction (`G_L`). -/
theorem hp_Rctr {n : ℕ} {Γ Δ : Multiset (Form Atm)} {X : Form Atm}
    (h : CSeqProvableH L n Γ (X ::ₘ X ::ₘ Δ)) : CSeqProvableH L n Γ (X ::ₘ Δ) :=
  (@hp_ctr_aux Atm L n Γ Δ X).2 h

end Contraction

end CSeqDeriv

end Papers.arxiv_2210_09937
