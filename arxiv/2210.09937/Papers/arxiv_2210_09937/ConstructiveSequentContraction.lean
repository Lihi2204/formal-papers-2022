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

import Mathlib.Data.Multiset.ZeroCons

/-!
# Constructive Left Contraction, Invertibility, Generalized Identity, and Fig. 5 Axioms

Height-preserving left invertibility (`hp_inv_andL`, `hp_inv_orL`, `hp_inv_impL_right`),
height-preserving left contraction (`hp_Lctr`), structural rules on `WSeqProvable`,
generalized identity (`init_general`), and cut-free Fig. 5 modal axiom derivations for the
fourteen constructive W-logics (`arXiv:2210.09937`, Sec. 3, Fig. 5, `prop:adm str rules`).

## Main declarations

- `Papers.arxiv_2210_09937.WSeqDeriv.hp_inv_andL`,
  `Papers.arxiv_2210_09937.WSeqDeriv.hp_inv_orL`,
  `Papers.arxiv_2210_09937.WSeqDeriv.hp_inv_impL_right`:
  height-preserving left invertibility for `WSeqProvableH`.
- `Papers.arxiv_2210_09937.WSeqDeriv.hp_Lctr`,
  `Papers.arxiv_2210_09937.WSeqProvable.ctrL`,
  `Papers.arxiv_2210_09937.WSeqProvable.ctrL_add`,
  `Papers.arxiv_2210_09937.WSeqProvable.wkL`,
  `Papers.arxiv_2210_09937.WSeqProvable.wkL_add`,
  `Papers.arxiv_2210_09937.WSeqProvable.wkR`,
  `Papers.arxiv_2210_09937.WSeqProvable.wk_of_subset`:
  height-preserving left contraction and weakening rules.
- `Papers.arxiv_2210_09937.WSeqDeriv.init_general`: generalized identity `G_{WL} ⊢ A ⇒ A`.
- `Papers.arxiv_2210_09937.wSeq_axDualAnd`, `Papers.arxiv_2210_09937.wSeq_axCBox`,
  `Papers.arxiv_2210_09937.wSeq_axKBox`, `Papers.arxiv_2210_09937.wSeq_axKDia`,
  `Papers.arxiv_2210_09937.wSeq_axNBox`, `Papers.arxiv_2210_09937.wSeq_axNDia`,
  `Papers.arxiv_2210_09937.wSeq_axTBox`, `Papers.arxiv_2210_09937.wSeq_axTDia`,
  `Papers.arxiv_2210_09937.wSeq_axD_of_hasEffectiveD`, `Papers.arxiv_2210_09937.wSeq_axD`,
  `Papers.arxiv_2210_09937.wSeq_axPBox_of_hasEffectiveP`,
  `Papers.arxiv_2210_09937.wSeq_axPDia_of_hasEffectiveP`:
  cut-free Fig. 5 modal axiom derivations in `G_{WL}`.

## Source correspondence

- Derivations of the modal axioms (Sec. 3, Fig. 5): `wSeq_axDualAnd` through
  `wSeq_axPDia_of_hasEffectiveP`.
- Height-preserving admissibility of left contraction (`prop:adm str rules`, Sec. 3.1):
  `WSeqDeriv.hp_Lctr`, `WSeqProvable.ctrL`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

namespace WSeqDeriv

section MultisetHelpers

variable {Atm : Type u} {L : ModalSystem}

private lemma mkProvH {n : ℕ} {Γ Γ' : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (hΓ : Γ = Γ') (d' : WSeqDeriv L Γ' Δ) (hd' : d'.height ≤ n) :
    WSeqProvableH L n Γ Δ := by
  subst hΓ; exact ⟨d', hd'⟩

private lemma multiset_cons_eq_peel {α : Type u} [DecidableEq α] {x y : α}
    {s t : Multiset α} (h : x ::ₘ s = y ::ₘ t) (hne : x ≠ y) :
    x ∈ t ∧ s = y ::ₘ t.erase x ∧ t = x ::ₘ t.erase x := by
  have hxt : x ∈ t := (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self x s)).resolve_left hne
  have hs := congrArg (·.erase x) h
  rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ hne.symm] at hs
  exact ⟨hxt, hs, (Multiset.cons_erase hxt).symm⟩

private lemma multiset_cons_eq_two_cons_peel {α : Type u} [DecidableEq α] {x y z : α}
    {s t : Multiset α} (h : x ::ₘ s = y ::ₘ z ::ₘ t) (hxy : x ≠ y) (hxz : x ≠ z) :
    x ∈ t ∧ s = y ::ₘ z ::ₘ t.erase x := by
  have hx := h ▸ Multiset.mem_cons_self x s
  have hxt : x ∈ t :=
    (Multiset.mem_cons.mp ((Multiset.mem_cons.mp hx).resolve_left hxy)).resolve_left hxz
  have hs := congrArg (·.erase x) h
  rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ hxy.symm,
    Multiset.erase_cons_tail _ hxz.symm] at hs
  exact ⟨hxt, hs⟩

private lemma not_mem_boxMultiset {x : Form Atm} {Λ : Multiset (Form Atm)}
    (hbox : ∀ A, x ≠ .box A) : x ∉ boxMultiset Λ := fun hm ↦ by
  obtain ⟨A, _, rfl⟩ := mem_boxMultiset.mp hm
  exact hbox A rfl

private lemma multiset_cons_eq_add_not_mem {α : Type u} [DecidableEq α] {x : α}
    {s a t : Multiset α} (h : x ::ₘ s = a + t) (ha : x ∉ a) :
    x ∈ t ∧ s = a + t.erase x := by
  have hxt : x ∈ t := (Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x s)).resolve_left ha
  have hs := congrArg (·.erase x) h
  rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxt] at hs
  exact ⟨hxt, hs⟩

private lemma multiset_cons_eq_add_box [DecidableEq Atm] {x : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} (h : x ::ₘ Γ = boxMultiset Λ + Γ') :
    (x ∈ Γ' ∧ Γ = boxMultiset Λ + Γ'.erase x) ∨
      (∃ y ∈ Λ, x = .box y ∧ Γ = boxMultiset (Λ.erase y) + Γ') := by
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x Γ) with hxMap | hxΓ'
  · obtain ⟨y, hyΛ, hxy⟩ := mem_boxMultiset.mp hxMap
    have hmap : boxMultiset Λ = .box y ::ₘ boxMultiset (Λ.erase y) := by
      conv_lhs => rw [← Multiset.cons_erase hyΛ, boxMultiset_cons]
    rw [hmap, ← hxy, Multiset.cons_add] at h
    exact Or.inr ⟨y, hyΛ, hxy, (Multiset.cons_inj_right x).mp h⟩
  · have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'] at he
    exact Or.inl ⟨hxΓ', he⟩

private lemma multiset_two_cons_eq_add_box [DecidableEq Atm] {x : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} (h : x ::ₘ x ::ₘ Γ = boxMultiset Λ + Γ') :
    (x ∈ Γ' ∧ x ::ₘ Γ = boxMultiset Λ + Γ'.erase x) ∨
      (∃ y ∈ Λ, x = .box y ∧ y ∈ Λ.erase y ∧ x ::ₘ Γ = boxMultiset (Λ.erase y) + Γ') := by
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self x _) with hxMap | hxΓ'
  · obtain ⟨y, hyΛ, hxy⟩ := mem_boxMultiset.mp hxMap
    have hmap : boxMultiset Λ = .box y ::ₘ boxMultiset (Λ.erase y) := by
      conv_lhs => rw [← Multiset.cons_erase hyΛ, boxMultiset_cons]
    have h_step := h
    rw [hmap, ← hxy, Multiset.cons_add] at h_step
    have h1 : x ::ₘ Γ = boxMultiset (Λ.erase y) + Γ' := (Multiset.cons_inj_right x).mp h_step
    rcases Multiset.mem_add.mp (h1 ▸ Multiset.mem_cons_self x Γ) with hxMap2 | hxΓ'2
    · obtain ⟨z, hzΛ, hxz⟩ := mem_boxMultiset.mp hxMap2
      have hzy : z = y := Form.box.inj (hxz.symm.trans hxy)
      subst hzy
      exact Or.inr ⟨z, hyΛ, hxy, hzΛ, h1⟩
    · refine Or.inl ⟨hxΓ'2, ?_⟩
      have he := congrArg (·.erase x) h
      rwa [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'2] at he
  · have he := congrArg (·.erase x) h
    rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hxΓ'] at he
    exact Or.inl ⟨hxΓ', he⟩

private lemma multiset_two_cons_eq_cons {α : Type u} [DecidableEq α] {x y : α}
    {s t : Multiset α} (h : x ::ₘ x ::ₘ s = y ::ₘ t) (hne : x ≠ y) :
    x ::ₘ s = y ::ₘ t.erase x := by
  have he := congrArg (·.erase x) h
  rwa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hne)] at he

private lemma multiset_two_cons_eq_two_cons {α : Type u} [DecidableEq α] {x y z : α}
    {s t : Multiset α} (h : x ::ₘ x ::ₘ s = y ::ₘ z ::ₘ t) (hnot : ¬(x = y ∧ x = z)) :
    x ::ₘ s = y ::ₘ z ::ₘ t.erase x := by
  by_cases hxy : x = y
  · subst hxy
    exact congrArg (x ::ₘ ·)
      (multiset_cons_eq_peel ((Multiset.cons_inj_right x).mp h) (fun hxz ↦ hnot ⟨rfl, hxz⟩)).2.1
  · by_cases hxz : x = z
    · subst hxz
      rw [Multiset.cons_swap y x t] at h
      rw [(multiset_cons_eq_peel ((Multiset.cons_inj_right x).mp h) hxy).2.1, Multiset.cons_swap]
    · have he := congrArg (·.erase x) h
      rwa [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxy),
        Multiset.erase_cons_tail _ (Ne.symm hxz)] at he

private lemma multiset_two_cons_eq_cons_add_box [DecidableEq Atm] {x p : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)} (hne : x ≠ p)
    (h : x ::ₘ x ::ₘ Γ = p ::ₘ (boxMultiset Λ + Γ')) :
    (x ::ₘ Γ = p ::ₘ (boxMultiset Λ + Γ'.erase x)) ∨
      (∃ y ∈ Λ, x = .box y ∧ y ∈ Λ.erase y ∧
        x ::ₘ Γ = p ::ₘ (boxMultiset (Λ.erase y) + Γ')) := by
  have hpΓ : p ∈ Γ := by
    have h0 := (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self p _)).resolve_left (Ne.symm hne)
    exact (Multiset.mem_cons.mp h0).resolve_left (Ne.symm hne)
  have he := congrArg (·.erase p) h
  rw [Multiset.erase_cons_tail _ hne, Multiset.erase_cons_tail _ hne,
    Multiset.erase_cons_head] at he
  rcases multiset_two_cons_eq_add_box he with ⟨_, h1⟩ | ⟨y, hy, rfl, hy', h1⟩
  · refine Or.inl ?_
    have h2 := congrArg (p ::ₘ ·) h1
    rwa [Multiset.cons_swap p x, Multiset.cons_erase hpΓ] at h2
  · refine Or.inr ⟨y, hy, rfl, hy', ?_⟩
    have h2 := congrArg (p ::ₘ ·) h1
    rwa [Multiset.cons_swap p (.box y), Multiset.cons_erase hpΓ] at h2

private lemma multiset_two_cons_eq_two_cons_add_box [DecidableEq Atm] {x A B : Form Atm}
    {Γ Λ Γ' : Multiset (Form Atm)}
    (h : x ::ₘ x ::ₘ Γ = .box A ::ₘ .dia B ::ₘ (boxMultiset Λ + Γ')) :
    (x ::ₘ Γ = .box A ::ₘ .dia B ::ₘ (boxMultiset Λ + Γ'.erase x)) ∨
      (∃ y ∈ Λ, x = .box y ∧ y ∈ Λ.erase y ∧
        x ::ₘ Γ = .box A ::ₘ .dia B ::ₘ (boxMultiset (Λ.erase y) + Γ')) ∨
      (x = .box A ∧ A ∈ Λ ∧ Γ = .dia B ::ₘ (boxMultiset (Λ.erase A) + Γ')) := by
  by_cases hxq : x = .dia B
  · subst hxq
    rw [Multiset.cons_swap (Form.box A) (Form.dia B), ← Multiset.cons_add] at h
    have ha : Form.dia B ∉ Form.box A ::ₘ boxMultiset Λ := by
      rw [Multiset.mem_cons, not_or]
      exact ⟨(fun h ↦ nomatch h), not_mem_boxMultiset (fun _ h ↦ nomatch h)⟩
    obtain ⟨_, hs⟩ :=
      multiset_cons_eq_add_not_mem ((Multiset.cons_inj_right (Form.dia B)).mp h) ha
    rw [Multiset.cons_add] at hs
    exact Or.inl (by rw [hs, Multiset.cons_swap (Form.box A) (Form.dia B)])
  · by_cases hxp : x = .box A
    · subst hxp
      have h1 : .box A ::ₘ Γ = .dia B ::ₘ (boxMultiset Λ + Γ') :=
        (Multiset.cons_inj_right _).mp h
      obtain ⟨hx, h2, _⟩ := multiset_cons_eq_peel h1 hxq
      rcases Multiset.mem_add.mp hx with hxMap | hxΓ'
      · obtain ⟨y, hy, hxy⟩ := mem_boxMultiset.mp hxMap
        have rya : y = A := (Form.box.inj hxy).symm
        subst rya
        have hmap : boxMultiset Λ = .box y ::ₘ boxMultiset (Λ.erase y) := by
          conv_lhs => rw [← Multiset.cons_erase hy, boxMultiset_cons]
        have he := congrArg (·.erase (.box y)) h1
        rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (Ne.symm hxq), hmap,
          Multiset.cons_add, Multiset.erase_cons_head] at he
        exact Or.inr (Or.inr ⟨rfl, hy, he⟩)
      · rw [Multiset.erase_add_right_pos _ hxΓ'] at h2
        exact Or.inl (by rw [h2])
    · have hpΓ : .box A ∈ Γ := by
        have hm : Form.box A ∈ x ::ₘ x ::ₘ Γ := h.symm ▸ Multiset.mem_cons_self (Form.box A) _
        have h0 := (Multiset.mem_cons.mp hm).resolve_left (Ne.symm hxp)
        exact (Multiset.mem_cons.mp h0).resolve_left (Ne.symm hxp)
      have h1 : x ::ₘ x ::ₘ Γ.erase (.box A) = .dia B ::ₘ (boxMultiset Λ + Γ') := by
        have he := congrArg (·.erase (.box A)) h
        rwa [Multiset.erase_cons_tail _ hxp, Multiset.erase_cons_tail _ hxp,
          Multiset.erase_cons_head] at he
      rcases multiset_two_cons_eq_cons_add_box hxq h1 with h2 | ⟨y, hy, rfl, hy', h2⟩
      · refine Or.inl ?_
        have h3 := congrArg (.box A ::ₘ ·) h2
        rwa [Multiset.cons_swap (.box A) x, Multiset.cons_erase hpΓ] at h3
      · refine Or.inr (Or.inl ⟨y, hy, rfl, hy', ?_⟩)
        have h3 := congrArg (.box A ::ₘ ·) h2
        rw [Multiset.cons_swap (Form.box A) (Form.box y), Multiset.cons_erase hpΓ] at h3
        exact h3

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

private lemma multiset_add_left_comm {α : Type u} (a b c : Multiset α) :
    a + (b + c) = b + (a + c) := by
  rw [← Multiset.add_assoc, Multiset.add_comm a b, Multiset.add_assoc]

private lemma multiset_cons2_swap1 {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = b ::ₘ c ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b, Multiset.cons_swap a c]

private lemma multiset_cons2_swap2 {α : Type u} (a b c d : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ d ::ₘ s = c ::ₘ d ::ₘ a ::ₘ b ::ₘ s := by
  rw [multiset_cons2_swap1 b c d, multiset_cons2_swap1 a c d]

end MultisetHelpers

section Invertibility

variable {Atm : Type u} {L : ModalSystem}

private lemma hp_inv_cons_rule {n : ℕ} {P M : Form Atm} {Γ Γ' Λ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hΓ₀ : P ::ₘ Γ = M ::ₘ Γ') (hne : P ≠ M)
    (mk : ∀ G, WSeqDeriv L (M ::ₘ G) Δ) (hmk : ∀ G, (mk G).height ≤ n) :
    WSeqProvableH L n (Λ + Γ) Δ := by
  classical
  obtain ⟨_, hΓ, _⟩ := multiset_cons_eq_peel hΓ₀ hne
  exact mkProvH (by rw [hΓ, Multiset.add_cons]) (mk (Λ + Γ'.erase P)) (hmk _)

private lemma hp_inv_add_box0_rule {n : ℕ} {P : Form Atm} {Γ Γ₁ Γ' Λ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hΓ₀ : P ::ₘ Γ = boxMultiset Γ₁ + Γ')
    (hbox : ∀ A, P ≠ .box A) (mk : ∀ G, WSeqDeriv L (boxMultiset Γ₁ + G) Δ)
    (hmk : ∀ G, (mk G).height ≤ n) :
    WSeqProvableH L n (Λ + Γ) Δ := by
  classical
  obtain ⟨_, hΓ⟩ := multiset_cons_eq_add_not_mem hΓ₀ (not_mem_boxMultiset hbox)
  exact mkProvH (by rw [hΓ, multiset_add_left_comm]) (mk (Λ + Γ'.erase P)) (hmk _)

private lemma hp_inv_cons_box_rule {n : ℕ} {P M : Form Atm} {Γ Γ₁ Γ' Λ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hΓ₀ : P ::ₘ Γ = M ::ₘ (boxMultiset Γ₁ + Γ')) (hne : P ≠ M)
    (hbox : ∀ A, P ≠ .box A) (mk : ∀ G, WSeqDeriv L (M ::ₘ (boxMultiset Γ₁ + G)) Δ)
    (hmk : ∀ G, (mk G).height ≤ n) :
    WSeqProvableH L n (Λ + Γ) Δ := by
  classical
  rw [← Multiset.cons_add] at hΓ₀
  have ha : P ∉ M ::ₘ boxMultiset Γ₁ := by simp [hne, not_mem_boxMultiset hbox]
  obtain ⟨_, hΓ⟩ := multiset_cons_eq_add_not_mem hΓ₀ ha
  rw [Multiset.cons_add] at hΓ
  exact mkProvH (by rw [hΓ, Multiset.add_cons, multiset_add_left_comm])
    (mk (Λ + Γ'.erase P)) (hmk _)

private lemma hp_inv_replace (P : Form Atm) (Λ : Multiset (Form Atm))
    (hNA : (∀ p, P ≠ .var p) ∧ P ≠ .bot ∧ (∀ X, P ≠ .box X) ∧ (∀ X, P ≠ .dia X))
    (hImp : ∀ C D : Form Atm, P = C.imp D → Λ = D ::ₘ 0)
    (hAnd : ∀ C D : Form Atm, P = C.and D → Λ = C ::ₘ D ::ₘ 0)
    (hOr : ∀ C D : Form Atm, P = C.or D → Λ = C ::ₘ 0 ∨ Λ = D ::ₘ 0) :
    ∀ n : ℕ, ∀ {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)},
      WSeqProvableH L n (P ::ₘ Γ) Δ → WSeqProvableH L n (Λ + Γ) Δ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ ⟨d, hd⟩
    generalize hΓ₀ : P ::ₘ Γ = Γ₀ at d
    cases d with
    | init Γ' p =>
      exact hp_inv_cons_rule hΓ₀ (hNA.1 p) (fun G ↦ .init G p) (fun _ ↦ Nat.zero_le _)
    | botL Γ' _ =>
      exact hp_inv_cons_rule hΓ₀ hNA.2.1 (fun G ↦ .botL G Δ) (fun _ ↦ Nat.zero_le _)
    | impL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_impL] at hd
      by_cases hEq : P = C.imp D
      · have hΓ' : Γ = Γ' := by rw [hEq] at hΓ₀; exact (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'; have hΛ := hImp C D hEq; subst hΛ
        exact mkProvH (by rw [Multiset.cons_add, Multiset.zero_add]) d₂ (by omega)
      · obtain ⟨_, hΓ, hΓ'⟩ := multiset_cons_eq_peel hΓ₀ hEq
        have r1 := ih d₁.height (by omega)
          (mkProvH (by rw [Multiset.cons_swap P (C.imp D), ← hΓ']) d₁ le_rfl)
        have r2 := ih d₂.height (by omega)
          (mkProvH (by rw [Multiset.cons_swap P D, ← hΓ']) d₂ le_rfl)
        rw [Multiset.add_cons] at r1 r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvH (by rw [hΓ, Multiset.add_cons])
          (.impL d₁' d₂') (by rw [height_impL]; omega)
    | impR d₀ =>
      rename_i C D
      simp only [height_impR] at hd
      have r0 := ih d₀.height (by omega)
        (mkProvH (by rw [Multiset.cons_swap P C, hΓ₀]) d₀ le_rfl)
      rw [Multiset.add_cons] at r0
      obtain ⟨d₀', h₀'⟩ := r0
      exact ⟨.impR d₀', by rw [height_impR]; omega⟩
    | andR d₁ d₂ =>
      simp only [height_andR] at hd
      obtain ⟨d₁', h₁'⟩ := ih d₁.height (by omega) (by rw [hΓ₀]; exact ⟨d₁, le_rfl⟩)
      obtain ⟨d₂', h₂'⟩ := ih d₂.height (by omega) (by rw [hΓ₀]; exact ⟨d₂, le_rfl⟩)
      exact ⟨.andR d₁' d₂', by rw [height_andR]; omega⟩
    | andL d₀ =>
      rename_i Γ' C D
      simp only [height_andL] at hd
      by_cases hEq : P = C.and D
      · have hΓ' : Γ = Γ' := by rw [hEq] at hΓ₀; exact (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'; have hΛ := hAnd C D hEq; subst hΛ
        exact mkProvH (by rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add])
          d₀ (by omega)
      · obtain ⟨_, hΓ, hΓ'⟩ := multiset_cons_eq_peel hΓ₀ hEq
        have r0 := ih d₀.height (by omega) (mkProvH (by rw [Multiset.cons_swap P C,
          congrArg (C ::ₘ ·) (Multiset.cons_swap P D _), ← hΓ']) d₀ le_rfl)
        rw [Multiset.add_cons, Multiset.add_cons] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvH (by rw [hΓ, Multiset.add_cons]) (.andL d₀') (by rw [height_andL]; omega)
    | orR₁ d₀ =>
      simp only [height_orR₁] at hd
      obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (by rw [hΓ₀]; exact ⟨d₀, le_rfl⟩)
      exact ⟨.orR₁ d₀', by rw [height_orR₁]; omega⟩
    | orR₂ d₀ =>
      simp only [height_orR₂] at hd
      obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (by rw [hΓ₀]; exact ⟨d₀, le_rfl⟩)
      exact ⟨.orR₂ d₀', by rw [height_orR₂]; omega⟩
    | orL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_orL] at hd
      by_cases hEq : P = C.or D
      · have hΓ' : Γ = Γ' := by rw [hEq] at hΓ₀; exact (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        rcases hOr C D hEq with rfl | rfl
        · exact mkProvH (by rw [Multiset.cons_add, Multiset.zero_add]) d₁ (by omega)
        · exact mkProvH (by rw [Multiset.cons_add, Multiset.zero_add]) d₂ (by omega)
      · obtain ⟨_, hΓ, hΓ'⟩ := multiset_cons_eq_peel hΓ₀ hEq
        have r1 := ih d₁.height (by omega)
          (mkProvH (by rw [Multiset.cons_swap P C, ← hΓ']) d₁ le_rfl)
        have r2 := ih d₂.height (by omega)
          (mkProvH (by rw [Multiset.cons_swap P D, ← hΓ']) d₂ le_rfl)
        rw [Multiset.add_cons] at r1 r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvH (by rw [hΓ, Multiset.add_cons])
          (.orL d₁' d₂') (by rw [height_orL]; omega)
    | mBox hnc Γ' d₀ =>
      exact hp_inv_cons_rule hΓ₀ (hNA.2.2.1 _) (.mBox hnc · d₀) (fun _ ↦ hd)
    | mDia hnc Γ' d₀ =>
      exact hp_inv_cons_rule hΓ₀ (hNA.2.2.2 _) (.mDia hnc · d₀) (fun _ ↦ hd)
    | dualAndM hnc Γ' _ d₀ =>
      obtain ⟨_, hΓ⟩ := multiset_cons_eq_two_cons_peel hΓ₀ (hNA.2.2.1 _) (hNA.2.2.2 _)
      exact mkProvH (by rw [hΓ, Multiset.add_cons, Multiset.add_cons])
        (.dualAndM hnc (Λ + Γ'.erase P) Δ d₀) hd
    | cBox hc hnn Γ₁ Γ' d₀ =>
      exact hp_inv_cons_box_rule hΓ₀ (hNA.2.2.1 _) hNA.2.2.1 (.cBox hc hnn Γ₁ · d₀) (fun _ ↦ hd)
    | cDia hc hnn Γ₁ Γ' d₀ =>
      exact hp_inv_cons_box_rule hΓ₀ (hNA.2.2.2 _) hNA.2.2.1 (.cDia hc hnn Γ₁ · d₀) (fun _ ↦ hd)
    | dualAndC hc hnn Γ₁ Γ' _ d₀ =>
      rename_i A B
      rw [← Multiset.cons_add (Form.dia B), ← Multiset.cons_add (Form.box A)] at hΓ₀
      have ha : P ∉ Form.box A ::ₘ Form.dia B ::ₘ boxMultiset Γ₁ := by
        simp [hNA.2.2.1 A, hNA.2.2.2 B, not_mem_boxMultiset hNA.2.2.1]
      obtain ⟨_, hΓ⟩ := multiset_cons_eq_add_not_mem hΓ₀ ha
      rw [Multiset.cons_add, Multiset.cons_add] at hΓ
      exact mkProvH
        (by rw [hΓ, Multiset.add_cons, Multiset.add_cons, multiset_add_left_comm])
        (.dualAndC hc hnn Γ₁ (Λ + Γ'.erase P) Δ d₀) hd
    | kBox hc hn Γ₁ Γ' d₀ =>
      exact hp_inv_add_box0_rule hΓ₀ hNA.2.2.1 (.kBox hc hn Γ₁ · d₀) (fun _ ↦ hd)
    | kDia hc hn Γ₁ Γ' d₀ =>
      exact hp_inv_cons_box_rule hΓ₀ (hNA.2.2.2 _) hNA.2.2.1 (.kDia hc hn Γ₁ · d₀) (fun _ ↦ hd)
    | dualAndK hc hn Γ₁ Γ' _ d₀ =>
      exact hp_inv_cons_box_rule hΓ₀ (hNA.2.2.2 _) hNA.2.2.1
        (.dualAndK hc hn Γ₁ · Δ d₀) (fun _ ↦ hd)
    | nBox hnc hn Γ' d₀ => exact ⟨.nBox hnc hn (Λ + Γ) d₀, hd⟩
    | nDia hnc hn Γ' _ d₀ =>
      exact hp_inv_cons_rule hΓ₀ (hNA.2.2.2 _) (.nDia hnc hn · Δ d₀) (fun _ ↦ hd)
    | pBox hp Γ' _ d₀ =>
      exact hp_inv_cons_rule hΓ₀ (hNA.2.2.1 _) (.pBox hp · Δ d₀) (fun _ ↦ hd)
    | pDia hp Γ' d₀ => exact ⟨.pDia hp (Λ + Γ) d₀, hd⟩
    | dRule hnc hd' Γ' d₀ =>
      exact hp_inv_cons_rule hΓ₀ (hNA.2.2.1 _) (.dRule hnc hd' · d₀) (fun _ ↦ hd)
    | dBox hnc hd' Γ' _ d₀ =>
      obtain ⟨_, hΓ⟩ := multiset_cons_eq_two_cons_peel hΓ₀ (hNA.2.2.1 _) (hNA.2.2.1 _)
      exact mkProvH (by rw [hΓ, Multiset.add_cons, Multiset.add_cons])
        (.dBox hnc hd' (Λ + Γ'.erase P) Δ d₀) hd
    | cdRule hc hd' Γ₁ Γ' d₀ =>
      exact hp_inv_add_box0_rule hΓ₀ hNA.2.2.1 (.cdRule hc hd' Γ₁ · d₀) (fun _ ↦ hd)
    | cdBox hc hd' Γ₁ Γ' _ d₀ =>
      exact hp_inv_add_box0_rule hΓ₀ hNA.2.2.1 (.cdBox hc hd' Γ₁ · Δ d₀) (fun _ ↦ hd)
    | tBox ht Γ' _ d₀ =>
      rename_i A
      simp only [height_tBox] at hd
      obtain ⟨_, hΓ, hΓ'⟩ := multiset_cons_eq_peel hΓ₀ (hNA.2.2.1 A)
      have hd₀ : WSeqProvableH L d₀.height (P ::ₘ (Form.box A ::ₘ A ::ₘ Γ'.erase P)) Δ := by
        rw [Multiset.cons_swap P (.box A), congrArg (Form.box A ::ₘ ·) (Multiset.cons_swap P A _),
          ← hΓ']
        exact ⟨d₀, le_rfl⟩
      have r0 := ih d₀.height (by omega) hd₀
      rw [Multiset.add_cons, Multiset.add_cons] at r0
      obtain ⟨d₀', h₀'⟩ := r0
      exact mkProvH (by rw [hΓ, Multiset.add_cons])
        (.tBox ht (Λ + Γ'.erase P) Δ d₀') (by rw [height_tBox]; omega)
    | tDia ht Γ' d₀ =>
      simp only [height_tDia] at hd
      obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (by rw [hΓ₀]; exact ⟨d₀, le_rfl⟩)
      exact ⟨.tDia ht (Λ + Γ) d₀', by rw [height_tDia]; omega⟩

/-- Height-preserving left invertibility for conjunction (`andL`). -/
theorem hp_inv_andL {n : ℕ} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (h : WSeqProvableH L n (A.and B ::ₘ Γ) Δ) :
    WSeqProvableH L n (A ::ₘ B ::ₘ Γ) Δ := by
  have h1 := hp_inv_replace (L := L) (A.and B) (A ::ₘ B ::ₘ 0)
    ⟨fun _ h ↦ (nomatch h), fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    (fun _ _ h ↦ (nomatch h)) (fun C D h ↦ by cases h; rfl) (fun _ _ h ↦ (nomatch h)) n h
  rwa [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add] at h1

/-- Height-preserving left invertibility for disjunction (`orL`). -/
theorem hp_inv_orL {n : ℕ} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {A B : Form Atm}
    (h : WSeqProvableH L n (A.or B ::ₘ Γ) Δ) :
    WSeqProvableH L n (A ::ₘ Γ) Δ ∧ WSeqProvableH L n (B ::ₘ Γ) Δ := by
  have hA := hp_inv_replace (L := L) (A.or B) (A ::ₘ 0)
    ⟨fun _ h ↦ (nomatch h), fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    (fun _ _ h ↦ (nomatch h)) (fun _ _ h ↦ (nomatch h))
    (fun C D h ↦ by cases h; exact Or.inl rfl) n h
  have hB := hp_inv_replace (L := L) (A.or B) (B ::ₘ 0)
    ⟨fun _ h ↦ (nomatch h), fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    (fun _ _ h ↦ (nomatch h)) (fun _ _ h ↦ (nomatch h))
    (fun C D h ↦ by cases h; exact Or.inr rfl) n h
  rw [Multiset.cons_add, Multiset.zero_add] at hA hB
  exact ⟨hA, hB⟩

/-- Height-preserving right-premiss invertibility for left implication (`impL`). -/
theorem hp_inv_impL_right {n : ℕ} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    {A B : Form Atm} (h : WSeqProvableH L n (A.imp B ::ₘ Γ) Δ) :
    WSeqProvableH L n (B ::ₘ Γ) Δ := by
  have hB := hp_inv_replace (L := L) (A.imp B) (B ::ₘ 0)
    ⟨fun _ h ↦ (nomatch h), fun h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩
    (fun C D h ↦ by cases h; rfl) (fun _ _ h ↦ (nomatch h)) (fun _ _ h ↦ (nomatch h)) n h
  rwa [Multiset.cons_add, Multiset.zero_add] at hB

end Invertibility

section Contraction

variable {Atm : Type u} {L : ModalSystem}

private lemma hasRuleP_of_not_hasC_hasD {L : ModalSystem}
    (hnc : L.hasC = false) (hd : L.hasD = true) : L.hasRuleP = true := by
  cases L <;> first | exact absurd hnc (by decide) | exact absurd hd (by decide) | decide

private lemma hp_Lctr_cons_rule {n : ℕ} {M X : Form Atm} {Γ Γ' : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hΓ₀ : X ::ₘ X ::ₘ Γ = M ::ₘ Γ')
    (mk : ∀ G, WSeqDeriv L (M ::ₘ G) Δ) (hmk : ∀ G, (mk G).height ≤ n) :
    WSeqProvableH L n (X ::ₘ Γ) Δ := by
  classical
  by_cases hEq : X = M
  · subst hEq; exact ⟨mk Γ, hmk Γ⟩
  · exact mkProvH (multiset_two_cons_eq_cons hΓ₀ hEq) (mk (Γ'.erase X)) (hmk _)

private lemma hp_Lctr_box0_rule {n : ℕ}
    {Γ₁ Γ' Γ : Multiset (Form Atm)} {Δ Δ₀ : Option (Form Atm)} {X : Form Atm}
    (ih : ∀ m < n, ∀ {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {X : Form Atm},
      WSeqProvableH L m (X ::ₘ X ::ₘ Γ) Δ → WSeqProvableH L m (X ::ₘ Γ) Δ)
    (mk : ∀ Γ₁ Γ', WSeqDeriv L Γ₁ Δ₀ → WSeqDeriv L (boxMultiset Γ₁ + Γ') Δ)
    (hmk : ∀ Γ₁ Γ' (d : WSeqDeriv L Γ₁ Δ₀), (mk Γ₁ Γ' d).height = d.height + 1)
    (hΓ₀ : X ::ₘ X ::ₘ Γ = boxMultiset Γ₁ + Γ') (d₀ : WSeqDeriv L Γ₁ Δ₀)
    (hd : d₀.height + 1 ≤ n) : WSeqProvableH L n (X ::ₘ Γ) Δ := by
  classical
  rcases multiset_two_cons_eq_add_box hΓ₀ with ⟨_, hΓ'⟩ | ⟨y, hy, rfl, hy', hΓ'⟩
  · exact mkProvH hΓ' (mk Γ₁ (Γ'.erase X) d₀) (by rw [hmk]; omega)
  · have r0 := ih d₀.height (by omega)
      (mkProvH (by rw [Multiset.cons_erase hy', Multiset.cons_erase hy]) d₀ le_rfl)
    rw [Multiset.cons_erase hy'] at r0
    obtain ⟨d₀', h₀'⟩ := r0
    exact mkProvH hΓ' (mk (Γ₁.erase y) Γ' d₀') (by rw [hmk]; omega)

private lemma hp_Lctr_dia_box_rule {n : ℕ} {A : Form Atm}
    {Γ₁ Γ' Γ : Multiset (Form Atm)} {Δ Δ₀ : Option (Form Atm)} {X : Form Atm}
    (ih : ∀ m < n, ∀ {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {X : Form Atm},
      WSeqProvableH L m (X ::ₘ X ::ₘ Γ) Δ → WSeqProvableH L m (X ::ₘ Γ) Δ)
    (mk : ∀ Γ₁ Γ', WSeqDeriv L (A ::ₘ Γ₁) Δ₀ → WSeqDeriv L (.dia A ::ₘ (boxMultiset Γ₁ + Γ')) Δ)
    (hmk : ∀ Γ₁ Γ' (d : WSeqDeriv L (A ::ₘ Γ₁) Δ₀), (mk Γ₁ Γ' d).height = d.height + 1)
    (hΓ₀ : X ::ₘ X ::ₘ Γ = .dia A ::ₘ (boxMultiset Γ₁ + Γ'))
    (d₀ : WSeqDeriv L (A ::ₘ Γ₁) Δ₀) (hd : d₀.height + 1 ≤ n) :
    WSeqProvableH L n (X ::ₘ Γ) Δ := by
  classical
  by_cases hEq : X = .dia A
  · subst hEq
    have h1 : .dia A ::ₘ Γ = boxMultiset Γ₁ + Γ' := (Multiset.cons_inj_right _).mp hΓ₀
    rcases multiset_cons_eq_add_box h1 with ⟨_, hΓ'⟩ | ⟨_, _, hyEq, _⟩
    · exact mkProvH (congrArg (.dia A ::ₘ ·) hΓ') (mk Γ₁ (Γ'.erase (.dia A)) d₀)
        (by rw [hmk]; exact hd)
    · cases hyEq
  · rcases multiset_two_cons_eq_cons_add_box hEq hΓ₀ with hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩
    · exact mkProvH hΓ' (mk Γ₁ (Γ'.erase X) d₀) (by rw [hmk]; exact hd)
    · have r0 := ih d₀.height (by omega) (mkProvH (by
        rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
        d₀ le_rfl)
      rw [Multiset.cons_swap y A, Multiset.cons_erase hy'] at r0
      obtain ⟨d₀', h₀'⟩ := r0
      exact mkProvH hΓ' (mk (Γ₁.erase y) Γ' d₀') (by rw [hmk]; omega)

/-- Height-preserving left contraction admissibility (`prop:adm str rules`) for
`WSeqProvableH`. -/
theorem hp_Lctr :
    ∀ {n : ℕ} {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {X : Form Atm},
      WSeqProvableH L n (X ::ₘ X ::ₘ Γ) Δ → WSeqProvableH L n (X ::ₘ Γ) Δ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ X ⟨d, hd⟩
    generalize hΓ₀ : X ::ₘ X ::ₘ Γ = Γ₀ at d
    cases d with
    | init Γ' p => exact hp_Lctr_cons_rule hΓ₀ (.init · p) (fun _ ↦ Nat.zero_le _)
    | botL Γ' _ => exact hp_Lctr_cons_rule hΓ₀ (.botL · Δ) (fun _ ↦ Nat.zero_le _)
    | impL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_impL] at hd
      by_cases hEq : X = C.imp D
      · subst hEq
        have hΓ' : C.imp D ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        obtain ⟨d₁', h₁'⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
        obtain ⟨d₂', h₂'⟩ := ih d₂.height (by omega)
          (hp_inv_impL_right (mkProvH (Multiset.cons_swap (C.imp D) D Γ) d₂ le_rfl))
        exact ⟨.impL d₁' d₂', by rw [height_impL]; omega⟩
      · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
        have r1 := ih d₁.height (by omega)
          (mkProvH (by rw [← multiset_cons2_swap1 (C.imp D) X X, he1]) d₁ le_rfl)
        have r2 := ih d₂.height (by omega)
          (mkProvH (by rw [← multiset_cons2_swap1 D X X, he1]) d₂ le_rfl)
        rw [Multiset.cons_swap X (C.imp D)] at r1; rw [Multiset.cons_swap X D] at r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvH he2 (.impL d₁' d₂') (by rw [height_impL]; omega)
    | impR d₀ =>
      rename_i C D
      simp only [height_impR] at hd
      have r0 := ih d₀.height (by omega)
        (mkProvH (by rw [← multiset_cons2_swap1 C X X, hΓ₀]) d₀ le_rfl)
      rw [Multiset.cons_swap X C] at r0
      obtain ⟨d₀', h₀'⟩ := r0
      exact ⟨.impR d₀', by rw [height_impR]; omega⟩
    | andR d₁ d₂ =>
      simp only [height_andR] at hd
      obtain ⟨d₁', h₁'⟩ := ih d₁.height (by omega) (by rw [hΓ₀]; exact ⟨d₁, le_rfl⟩)
      obtain ⟨d₂', h₂'⟩ := ih d₂.height (by omega) (by rw [hΓ₀]; exact ⟨d₂, le_rfl⟩)
      exact ⟨.andR d₁' d₂', by rw [height_andR]; omega⟩
    | andL d₀ =>
      rename_i Γ' C D
      simp only [height_andL] at hd
      by_cases hEq : X = C.and D
      · subst hEq
        have hΓ' : C.and D ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        have h0 := hp_inv_andL (mkProvH (multiset_cons2_swap1 (C.and D) C D Γ) d₀ le_rfl)
        rw [congrArg (C ::ₘ ·) (Multiset.cons_swap D C (D ::ₘ Γ))] at h0
        have hc1 := ih d₀.height (by omega) h0
        rw [multiset_cons2_swap1 C D D] at hc1
        have hc2 := ih d₀.height (by omega) hc1
        rw [Multiset.cons_swap D C] at hc2
        obtain ⟨d₀', h₀'⟩ := hc2
        exact ⟨.andL d₀', by rw [height_andL]; omega⟩
      · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
        have r0 := ih d₀.height (by omega)
          (mkProvH (by rw [← multiset_cons2_swap2 C D X X, he1]) d₀ le_rfl)
        rw [multiset_cons2_swap1 X C D] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvH he2 (.andL d₀') (by rw [height_andL]; omega)
    | orR₁ d₀ =>
      simp only [height_orR₁] at hd
      obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (by rw [hΓ₀]; exact ⟨d₀, le_rfl⟩)
      exact ⟨.orR₁ d₀', by rw [height_orR₁]; omega⟩
    | orR₂ d₀ =>
      simp only [height_orR₂] at hd
      obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (by rw [hΓ₀]; exact ⟨d₀, le_rfl⟩)
      exact ⟨.orR₂ d₀', by rw [height_orR₂]; omega⟩
    | orL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_orL] at hd
      by_cases hEq : X = C.or D
      · subst hEq
        have hΓ' : C.or D ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        obtain ⟨d₁', h₁'⟩ := ih d₁.height (by omega)
          (hp_inv_orL (mkProvH (Multiset.cons_swap (C.or D) C Γ) d₁ le_rfl)).1
        obtain ⟨d₂', h₂'⟩ := ih d₂.height (by omega)
          (hp_inv_orL (mkProvH (Multiset.cons_swap (C.or D) D Γ) d₂ le_rfl)).2
        exact ⟨.orL d₁' d₂', by rw [height_orL]; omega⟩
      · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
        have r1 := ih d₁.height (by omega)
          (mkProvH (by rw [← multiset_cons2_swap1 C X X, he1]) d₁ le_rfl)
        have r2 := ih d₂.height (by omega)
          (mkProvH (by rw [← multiset_cons2_swap1 D X X, he1]) d₂ le_rfl)
        rw [Multiset.cons_swap X C] at r1; rw [Multiset.cons_swap X D] at r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvH he2 (.orL d₁' d₂') (by rw [height_orL]; omega)
    | mBox hnc Γ' d₀ => exact hp_Lctr_cons_rule hΓ₀ (.mBox hnc · d₀) (fun _ ↦ hd)
    | mDia hnc Γ' d₀ => exact hp_Lctr_cons_rule hΓ₀ (.mDia hnc · d₀) (fun _ ↦ hd)
    | dualAndM hnc Γ' _ d₀ =>
      exact mkProvH (multiset_two_cons_eq_two_cons hΓ₀ (by rintro ⟨rfl, h⟩; cases h))
        (.dualAndM hnc (Γ'.erase X) Δ d₀) hd
    | cBox hc hnn Γ₁ Γ' d₀ =>
      rename_i A B
      simp only [height_cBox] at hd
      by_cases hEq : X = .box A
      · subst hEq
        have h1 : .box A ::ₘ Γ = boxMultiset Γ₁ + Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        rcases multiset_cons_eq_add_box h1 with ⟨_, hΓ'⟩ | ⟨y, hy, hyEq, hΓ'⟩
        · exact mkProvH (congrArg (.box A ::ₘ ·) hΓ')
            (.cBox hc hnn Γ₁ (Γ'.erase (.box A)) d₀) (by rw [height_cBox]; omega)
        · have rya : y = A := (Form.box.inj hyEq).symm
          subst rya
          obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega)
            (mkProvH (congrArg (y ::ₘ ·) (Multiset.cons_erase hy)) d₀ le_rfl)
          exact mkProvH (congrArg (.box y ::ₘ ·) hΓ')
            (.cBox hc hnn (Γ₁.erase y) Γ' d₀') (by rw [height_cBox]; omega)
      · rcases multiset_two_cons_eq_cons_add_box hEq hΓ₀ with hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩
        · exact mkProvH hΓ' (.cBox hc hnn Γ₁ (Γ'.erase X) d₀) (by rw [height_cBox]; omega)
        · have r0 := ih d₀.height (by omega) (mkProvH (by
            rw [← multiset_cons2_swap1 A y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
            d₀ le_rfl)
          rw [Multiset.cons_swap y A, Multiset.cons_erase hy'] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvH hΓ' (.cBox hc hnn (Γ₁.erase y) Γ' d₀') (by rw [height_cBox]; omega)
    | cDia hc hnn Γ₁ Γ' d₀ =>
      simp only [height_cDia] at hd
      exact hp_Lctr_dia_box_rule ih (fun Λ Δ₀ d ↦ .cDia hc hnn Λ Δ₀ d)
        (fun Λ Δ₀ d ↦ height_cDia hc hnn Λ Δ₀ d) hΓ₀ d₀ hd
    | dualAndC hc hnn Γ₁ Γ' _ d₀ =>
      rename_i A B
      simp only [height_dualAndC] at hd
      rcases multiset_two_cons_eq_two_cons_add_box hΓ₀ with
          hΓ' | ⟨y, hy, rfl, hy', hΓ'⟩ | ⟨rfl, hy, hΓ'⟩
      · exact mkProvH hΓ' (.dualAndC hc hnn Γ₁ (Γ'.erase X) Δ d₀) (by rw [height_dualAndC]; omega)
      · have r0 := ih d₀.height (by omega) (mkProvH (by
          rw [← multiset_cons2_swap2 A B y y, Multiset.cons_erase hy', Multiset.cons_erase hy])
          d₀ le_rfl)
        rw [multiset_cons2_swap1 y A B, Multiset.cons_erase hy'] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvH hΓ' (.dualAndC hc hnn (Γ₁.erase y) Γ' Δ d₀')
          (by rw [height_dualAndC]; omega)
      · have hPre : A ::ₘ A ::ₘ (B ::ₘ Γ₁.erase A) = A ::ₘ B ::ₘ Γ₁ :=
          (congrArg (A ::ₘ ·) (Multiset.cons_swap A B (Γ₁.erase A))).trans
            (congrArg (A ::ₘ B ::ₘ ·) (Multiset.cons_erase hy))
        obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (mkProvH hPre d₀ le_rfl)
        exact mkProvH (congrArg (.box A ::ₘ ·) hΓ')
          (.dualAndC hc hnn (Γ₁.erase A) Γ' Δ d₀') (by rw [height_dualAndC]; omega)
    | kBox hc hn Γ₁ Γ' d₀ =>
      simp only [height_kBox] at hd
      exact hp_Lctr_box0_rule ih (fun Λ Δ₀ d ↦ .kBox hc hn Λ Δ₀ d)
        (fun Λ Δ₀ d ↦ height_kBox hc hn Λ Δ₀ d) hΓ₀ d₀ hd
    | kDia hc hn Γ₁ Γ' d₀ =>
      simp only [height_kDia] at hd
      exact hp_Lctr_dia_box_rule ih (fun Λ Δ₀ d ↦ .kDia hc hn Λ Δ₀ d)
        (fun Λ Δ₀ d ↦ height_kDia hc hn Λ Δ₀ d) hΓ₀ d₀ hd
    | dualAndK hc hn Γ₁ Γ' _ d₀ =>
      simp only [height_dualAndK] at hd
      exact hp_Lctr_dia_box_rule ih (fun Λ Γ₀' d ↦ .dualAndK hc hn Λ Γ₀' Δ d)
        (fun Λ Γ₀' d ↦ height_dualAndK hc hn Λ Γ₀' Δ d) hΓ₀ d₀ hd
    | nBox hnc hn Γ' d₀ => exact ⟨.nBox hnc hn (X ::ₘ Γ) d₀, hd⟩
    | nDia hnc hn Γ' _ d₀ => exact hp_Lctr_cons_rule hΓ₀ (.nDia hnc hn · Δ d₀) (fun _ ↦ hd)
    | pBox hp Γ' _ d₀ => exact hp_Lctr_cons_rule hΓ₀ (.pBox hp · Δ d₀) (fun _ ↦ hd)
    | pDia hp Γ' d₀ => exact ⟨.pDia hp (X ::ₘ Γ) d₀, hd⟩
    | dRule hnc hd' Γ' d₀ => exact hp_Lctr_cons_rule hΓ₀ (.dRule hnc hd' · d₀) (fun _ ↦ hd)
    | dBox hnc hd' Γ' _ d₀ =>
      rename_i A B
      simp only [height_dBox] at hd
      by_cases hAnd : X = .box A ∧ X = .box B
      · obtain ⟨rfl, hAB⟩ := hAnd
        have rba : B = A := Form.box.inj hAB.symm
        have hEq : ({A, B} : Multiset (Form Atm)) = A ::ₘ A ::ₘ 0 := by
          rw [rba, Multiset.insert_eq_cons, Multiset.cons_zero]
        have r0 := ih d₀.height (by omega) (mkProvH hEq.symm d₀ le_rfl)
        rw [Multiset.cons_zero] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact ⟨.pBox (hasRuleP_of_not_hasC_hasD hnc hd') Γ Δ d₀', by rw [height_pBox]; omega⟩
      · exact mkProvH (multiset_two_cons_eq_two_cons hΓ₀ hAnd)
          (.dBox hnc hd' (Γ'.erase X) Δ d₀) (by rw [height_dBox]; omega)
    | cdRule hc hd' Γ₁ Γ' d₀ =>
      simp only [height_cdRule] at hd
      exact hp_Lctr_box0_rule ih (fun Λ Δ₀ d ↦ .cdRule hc hd' Λ Δ₀ d)
        (fun Λ Δ₀ d ↦ height_cdRule hc hd' Λ Δ₀ d) hΓ₀ d₀ hd
    | cdBox hc hd' Γ₁ Γ' _ d₀ =>
      simp only [height_cdBox] at hd
      exact hp_Lctr_box0_rule ih (fun Λ Γ₀' d ↦ .cdBox hc hd' Λ Γ₀' Δ d)
        (fun Λ Γ₀' d ↦ height_cdBox hc hd' Λ Γ₀' Δ d) hΓ₀ d₀ hd
    | tBox ht Γ' _ d₀ =>
      rename_i A
      simp only [height_tBox] at hd
      by_cases hEq : X = .box A
      · subst hEq
        have hΓ' : .box A ::ₘ Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega)
          (mkProvH (congrArg (.box A ::ₘ ·) (Multiset.cons_swap (.box A) A Γ)) d₀ le_rfl)
        exact ⟨.tBox ht Γ Δ d₀', by rw [height_tBox]; omega⟩
      · obtain ⟨_, he1, he2⟩ := multiset_two_cons_eq_cons_peel hΓ₀ hEq
        have r0 := ih d₀.height (by omega)
          (mkProvH (by rw [← multiset_cons2_swap2 (.box A) A X X, he1]) d₀ le_rfl)
        rw [multiset_cons2_swap1 X (.box A) A] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvH he2 (.tBox ht (X ::ₘ Γ.erase (.box A)) Δ d₀') (by rw [height_tBox]; omega)
    | tDia ht Γ' d₀ =>
      simp only [height_tDia] at hd
      obtain ⟨d₀', h₀'⟩ := ih d₀.height (by omega) (by rw [hΓ₀]; exact ⟨d₀, le_rfl⟩)
      exact ⟨.tDia ht (X ::ₘ Γ) d₀', by rw [height_tDia]; omega⟩

/-- Multi-formula height-preserving left contraction (`Γ₁ + Γ₁ + Γ`). -/
theorem hp_Lctr_add {n : ℕ} {Γ₁ Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h : WSeqProvableH L n (Γ₁ + Γ₁ + Γ) Δ) : WSeqProvableH L n (Γ₁ + Γ) Δ := by
  induction Γ₁ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons A Γ₁' ih =>
    rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_add] at h
    have h' : WSeqProvableH L n (Γ₁' + Γ₁' + (A ::ₘ Γ)) Δ := by
      simpa [Multiset.add_cons] using hp_Lctr h
    simpa [Multiset.add_cons] using ih h'

end Contraction

end WSeqDeriv

namespace WSeqProvable

section Structural

variable {Atm : Type u} {L : ModalSystem}

/-- Single-formula left weakening for `WSeqProvable`. -/
theorem wkL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (A : Form Atm)
    (h : WSeqProvable L Γ Δ) : WSeqProvable L (A ::ₘ Γ) Δ :=
  let ⟨d⟩ := h; let ⟨d', _⟩ := WSeqDeriv.hp_Lwk A d; ⟨d'⟩

/-- Multi-formula left weakening (`Γ₁ + Γ`) for `WSeqProvable`. -/
theorem wkL_add {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} (Γ₁ : Multiset (Form Atm))
    (h : WSeqProvable L Γ Δ) : WSeqProvable L (Γ₁ + Γ) Δ := by
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Γ₁' ih => rw [Multiset.cons_add]; exact wkL A ih

/-- Right weakening from empty succedent `none` for `WSeqProvable`. -/
theorem wkR {Γ : Multiset (Form Atm)} (Δ : Option (Form Atm))
    (h : WSeqProvable L Γ none) : WSeqProvable L Γ Δ :=
  let ⟨d⟩ := h; let ⟨d', _⟩ := WSeqDeriv.hp_Rwk Δ d; ⟨d'⟩

/-- Single-formula left contraction for `WSeqProvable`. -/
theorem ctrL {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} {X : Form Atm}
    (h : WSeqProvable L (X ::ₘ X ::ₘ Γ) Δ) : WSeqProvable L (X ::ₘ Γ) Δ :=
  let ⟨n, hn⟩ := wSeqProvable_iff_exists_height.mp h
  wSeqProvable_iff_exists_height.mpr ⟨n, WSeqDeriv.hp_Lctr hn⟩

/-- Multi-formula left contraction (`Γ₁ + Γ₁ + Γ`) for `WSeqProvable`. -/
theorem ctrL_add {Γ₁ Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (h : WSeqProvable L (Γ₁ + Γ₁ + Γ) Δ) : WSeqProvable L (Γ₁ + Γ) Δ :=
  let ⟨n, hn⟩ := wSeqProvable_iff_exists_height.mp h
  wSeqProvable_iff_exists_height.mpr ⟨n, WSeqDeriv.hp_Lctr_add hn⟩

private theorem absorb_of_subset {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (h : WSeqProvable L (Γ₁ + Γ₂) Δ) : WSeqProvable L Γ₂ Δ := by
  classical
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Γ₁' ih =>
    have hA : A ∈ Γ₂ := hsub A (Multiset.mem_cons_self A Γ₁')
    rw [Multiset.cons_add] at h
    have h1 : WSeqProvable L (A ::ₘ A ::ₘ (Γ₁' + Γ₂.erase A)) Δ := by
      rwa [← Multiset.add_cons, Multiset.cons_erase hA]
    have h2 : WSeqProvable L (A ::ₘ (Γ₁' + Γ₂.erase A)) Δ := ctrL h1
    rw [← Multiset.add_cons, Multiset.cons_erase hA] at h2
    exact ih (fun x hx ↦ hsub x (Multiset.mem_cons_of_mem hx)) h2

/-- Subset left weakening (`∀ x ∈ Γ₁, x ∈ Γ₂`) for `WSeqProvable`. -/
theorem wk_of_subset {Γ₁ Γ₂ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (hsub : ∀ x ∈ Γ₁, x ∈ Γ₂) (h : WSeqProvable L Γ₁ Δ) : WSeqProvable L Γ₂ Δ := by
  have h1 : WSeqProvable L (Γ₁ + Γ₂) Δ := by rw [Multiset.add_comm]; exact wkL_add Γ₂ h
  exact absorb_of_subset hsub h1

end Structural

end WSeqProvable

namespace WSeqDeriv

section Identity

variable {Atm : Type u} {L : ModalSystem}

/-- Generalized identity axiom `G_{WL} ⊢ A ⇒ A` for arbitrary modal formulas `A`. -/
theorem init_general (A : Form Atm) : WSeqProvable L {A} (some A) := by
  induction A with
  | var p => exact ⟨.init 0 p⟩
  | bot => exact ⟨.botL 0 (some .bot)⟩
  | and A B ihA ihB =>
    obtain ⟨dA⟩ := WSeqProvable.wkL B ihA; obtain ⟨dB⟩ := WSeqProvable.wkL A ihB
    rw [← Multiset.cons_zero A, Multiset.cons_swap] at dA; rw [← Multiset.cons_zero B] at dB
    exact ⟨.andL (.andR dA dB)⟩
  | or A B ihA ihB =>
    obtain ⟨dA⟩ := ihA; obtain ⟨dB⟩ := ihB
    rw [← Multiset.cons_zero A] at dA; rw [← Multiset.cons_zero B] at dB
    exact ⟨.orL (.orR₁ dA) (.orR₂ dB)⟩
  | imp A B ihA ihB =>
    obtain ⟨dA⟩ := WSeqProvable.wkL (A.imp B) ihA; obtain ⟨dB⟩ := WSeqProvable.wkL A ihB
    rw [← Multiset.cons_zero B, Multiset.cons_swap, Multiset.cons_zero] at dB
    have dImp := WSeqDeriv.impL dA dB
    rw [← Multiset.cons_zero A, Multiset.cons_swap, Multiset.cons_zero] at dImp
    exact ⟨.impR dImp⟩
  | box A ihA =>
    obtain ⟨dA⟩ := ihA
    cases hC : L.hasC
    · exact ⟨.mBox hC 0 dA⟩
    · cases hN : L.hasN
      · rw [← Multiset.cons_zero A] at dA; simpa using ⟨WSeqDeriv.cBox hC hN 0 0 dA⟩
      · simpa using ⟨WSeqDeriv.kBox hC hN {A} 0 dA⟩
  | dia A ihA =>
    obtain ⟨dA⟩ := ihA
    cases hC : L.hasC
    · exact ⟨.mDia hC 0 dA⟩
    · cases hN : L.hasN
      · rw [← Multiset.cons_zero A] at dA; simpa using ⟨WSeqDeriv.cDia hC hN 0 0 dA⟩
      · rw [← Multiset.cons_zero A] at dA; simpa using ⟨WSeqDeriv.kDia hC hN 0 0 dA⟩

end Identity

end WSeqDeriv

section Fig5Axioms

variable {Atm : Type u} {L : ModalSystem}

private lemma wSeq_imp_elim (A B : Form Atm) : WSeqProvable L (A.imp B ::ₘ {A}) (some B) := by
  obtain ⟨dA⟩ := WSeqProvable.wkL (A.imp B) (WSeqDeriv.init_general A (L := L))
  obtain ⟨dB⟩ := WSeqProvable.wkL A (WSeqDeriv.init_general B (L := L))
  rw [← Multiset.cons_zero B, Multiset.cons_swap, Multiset.cons_zero] at dB
  exact ⟨.impL dA dB⟩

private def wSeq_top : WSeqDeriv L 0 (some (Form.top : Form Atm)) :=
  .impR (.botL 0 (some .bot))

private lemma hasRuleP_of_hasEffectiveP_not_T_not_C {L : ModalSystem}
    (hP : L.hasEffectiveP = true) (hT : L.hasT = false) (hC : L.hasC = false) :
    L.hasRuleP = true := by
  cases L <;> first
    | exact absurd hP (by decide) | exact absurd hT (by decide)
    | exact absurd hC (by decide) | decide

private lemma hasD_of_hasEffectiveP_not_T_hasC {L : ModalSystem}
    (hP : L.hasEffectiveP = true) (hT : L.hasT = false) (hC : L.hasC = true) :
    L.hasD = true := by
  cases L <;> first
    | exact absurd hP (by decide) | exact absurd hT (by decide)
    | exact absurd hC (by decide) | decide

/-- Cut-free Fig. 5 derivation of `¬(□A ∧ ◇¬A)` in `WSeqProvable L`. -/
theorem wSeq_axDualAnd (A : Form Atm) :
    WSeqProvable L 0 (some ((Form.box A).and (Form.dia A.neg)).neg) := by
  obtain ⟨dA⟩ := WSeqProvable.wkL A.neg (WSeqDeriv.init_general A (L := L))
  have dBase : WSeqDeriv L (A.neg ::ₘ {A}) none := .impL dA (.botL {A} none)
  cases hC : L.hasC
  · have dBase' : WSeqDeriv L {A, A.neg} none := by
      simpa [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.cons_swap] using dBase
    exact ⟨.impR (.andL (.dualAndM hC 0 (some .bot) dBase'))⟩
  · cases hN : L.hasN
    · rw [← Multiset.cons_zero A, Multiset.cons_swap] at dBase
      have d := WSeqDeriv.dualAndC hC hN 0 0 (some .bot) dBase
      rw [boxMultiset_zero, Multiset.zero_add] at d; exact ⟨.impR (.andL d)⟩
    · have d := WSeqDeriv.dualAndK hC hN {A} 0 (some .bot) dBase
      rw [boxMultiset_singleton, Multiset.add_zero, ← Multiset.cons_zero (Form.box A),
        Multiset.cons_swap] at d
      exact ⟨.impR (.andL d)⟩

/-- Cut-free Fig. 5 derivation of `(□A ∧ □B) → □(A ∧ B)` when `L.hasC = true`. -/
theorem wSeq_axCBox (hC : L.hasC = true) (A B : Form Atm) :
    WSeqProvable L 0 (some (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))) := by
  obtain ⟨dA⟩ := WSeqProvable.wkL B (WSeqDeriv.init_general A (L := L))
  obtain ⟨dB⟩ := WSeqProvable.wkL A (WSeqDeriv.init_general B (L := L))
  rw [← Multiset.cons_zero A, Multiset.cons_swap] at dA; rw [← Multiset.cons_zero B] at dB
  have dAB : WSeqDeriv L (A ::ₘ B ::ₘ 0) (some (A.and B)) := .andR dA dB
  cases hN : L.hasN
  · have d := WSeqDeriv.cBox hC hN (B ::ₘ 0) 0 dAB
    rw [boxMultiset_cons, boxMultiset_zero, Multiset.add_zero] at d; exact ⟨.impR (.andL d)⟩
  · have d := WSeqDeriv.kBox hC hN (A ::ₘ B ::ₘ 0) 0 dAB
    rw [boxMultiset_cons, boxMultiset_cons, boxMultiset_zero, Multiset.add_zero] at d
    exact ⟨.impR (.andL d)⟩

/-- Cut-free Fig. 5 derivation of `□(A → B) → (□A → □B)` when `L.hasC = true`. -/
theorem wSeq_axKBox (hC : L.hasC = true) (A B : Form Atm) :
    WSeqProvable L 0 (some ((Form.box (A.imp B)).imp ((Form.box A).imp (Form.box B)))) := by
  obtain ⟨dImp⟩ := wSeq_imp_elim (L := L) A B
  cases hN : L.hasN
  · have d := WSeqDeriv.cBox hC hN {A} 0 dImp
    rw [boxMultiset_singleton, Multiset.add_zero, ← Multiset.cons_zero (Form.box A),
      Multiset.cons_swap] at d
    exact ⟨.impR (.impR d)⟩
  · have d := WSeqDeriv.kBox hC hN (A.imp B ::ₘ {A}) 0 dImp
    rw [boxMultiset_cons, boxMultiset_singleton, Multiset.add_zero,
      ← Multiset.cons_zero (Form.box A), Multiset.cons_swap] at d
    exact ⟨.impR (.impR d)⟩

/-- Cut-free Fig. 5 derivation of `□(A → B) → (◇A → ◇B)` when `L.hasC = true`. -/
theorem wSeq_axKDia (hC : L.hasC = true) (A B : Form Atm) :
    WSeqProvable L 0 (some ((Form.box (A.imp B)).imp ((Form.dia A).imp (Form.dia B)))) := by
  obtain ⟨dImp⟩ := wSeq_imp_elim (L := L) A B
  rw [← Multiset.cons_zero A, Multiset.cons_swap, Multiset.cons_zero] at dImp
  cases hN : L.hasN
  · have d := WSeqDeriv.cDia hC hN {A.imp B} 0 dImp
    rw [boxMultiset_singleton, Multiset.add_zero] at d; exact ⟨.impR (.impR d)⟩
  · have d := WSeqDeriv.kDia hC hN {A.imp B} 0 dImp
    rw [boxMultiset_singleton, Multiset.add_zero] at d; exact ⟨.impR (.impR d)⟩

/-- Cut-free Fig. 5 derivation of `□⊤` when `L.hasN = true`. -/
theorem wSeq_axNBox (hN : L.hasN = true) :
    WSeqProvable L 0 (some (Form.box (Form.top : Form Atm))) := by
  cases hC : L.hasC
  · exact ⟨.nBox hC hN 0 wSeq_top⟩
  · simpa using ⟨WSeqDeriv.kBox hC hN 0 0 wSeq_top⟩

/-- Cut-free Fig. 5 derivation of `¬◇⊥` when `L.hasN = true`. -/
theorem wSeq_axNDia (hN : L.hasN = true) :
    WSeqProvable L 0 (some (Form.dia (Form.bot : Form Atm)).neg) := by
  have dBot : WSeqDeriv L ({.bot} : Multiset (Form Atm)) none := .botL 0 none
  cases hC : L.hasC
  · exact ⟨.impR (.nDia hC hN 0 (some .bot) dBot)⟩
  · have d := WSeqDeriv.dualAndK hC hN 0 0 (some .bot) dBot
    rw [boxMultiset_zero, Multiset.zero_add] at d; exact ⟨.impR d⟩

/-- Cut-free Fig. 5 derivation of `□A → A` when `L.hasT = true`. -/
theorem wSeq_axTBox (hT : L.hasT = true) (A : Form Atm) :
    WSeqProvable L 0 (some ((Form.box A).imp A)) := by
  obtain ⟨dA⟩ := WSeqProvable.wkL (.box A) (WSeqDeriv.init_general A (L := L))
  rw [← Multiset.cons_zero A] at dA; exact ⟨.impR (.tBox hT 0 (some A) dA)⟩

/-- Cut-free Fig. 5 derivation of `A → ◇A` when `L.hasT = true`. -/
theorem wSeq_axTDia (hT : L.hasT = true) (A : Form Atm) :
    WSeqProvable L 0 (some (A.imp (Form.dia A))) := by
  obtain ⟨dA⟩ := WSeqDeriv.init_general A (L := L)
  rw [← Multiset.cons_zero A] at dA; exact ⟨.impR (.tDia hT (A ::ₘ 0) dA)⟩

/-- Cut-free Fig. 5 derivation of `□A → ◇A` whenever `L.hasEffectiveD = true`. -/
theorem wSeq_axD_of_hasEffectiveD (hD : L.hasEffectiveD = true) (A : Form Atm) :
    WSeqProvable L 0 (some ((Form.box A).imp (Form.dia A))) := by
  cases hT : L.hasT
  · have hd : L.hasD = true := by
      simp only [ModalSystem.hasEffectiveD_def, hT, Bool.or_false] at hD; exact hD
    obtain ⟨dA⟩ := WSeqDeriv.init_general A (L := L)
    cases hC : L.hasC
    · exact ⟨.impR (.dRule hC hd 0 dA)⟩
    · have d := WSeqDeriv.cdRule hC hd {A} 0 dA
      rw [boxMultiset_singleton, Multiset.add_zero] at d; exact ⟨.impR d⟩
  · obtain ⟨dA⟩ := WSeqProvable.wkL (.box A) (WSeqDeriv.init_general A (L := L))
    rw [← Multiset.cons_zero A] at dA
    exact ⟨.impR (.tBox hT 0 (some (.dia A)) (.tDia hT _ dA))⟩

/-- Cut-free Fig. 5 derivation of `□A → ◇A` when `L.hasD = true`. -/
theorem wSeq_axD (hD : L.hasD = true) (A : Form Atm) :
    WSeqProvable L 0 (some ((Form.box A).imp (Form.dia A))) :=
  wSeq_axD_of_hasEffectiveD (by simp only [ModalSystem.hasEffectiveD_def, hD, Bool.true_or]) A

/-- Cut-free Fig. 5 derivation of `¬□⊥` whenever `L.hasEffectiveP = true`. -/
theorem wSeq_axPBox_of_hasEffectiveP (hP : L.hasEffectiveP = true) :
    WSeqProvable L 0 (some (Form.box (Form.bot : Form Atm)).neg) := by
  cases hT : L.hasT
  · cases hC : L.hasC
    · exact ⟨.impR (.pBox (hasRuleP_of_hasEffectiveP_not_T_not_C hP hT hC) 0 _ (.botL 0 none))⟩
    · have hd := hasD_of_hasEffectiveP_not_T_hasC hP hT hC
      have d := WSeqDeriv.cdBox hC hd ({.bot} : Multiset (Form Atm)) 0 (some .bot) (.botL 0 none)
      rw [boxMultiset_singleton, Multiset.add_zero] at d; exact ⟨.impR d⟩
  · have dBot : WSeqDeriv L (Form.box (Form.bot : Form Atm) ::ₘ .bot ::ₘ 0) (some .bot) := by
      rw [Multiset.cons_swap]; exact .botL {.box .bot} (some .bot)
    exact ⟨.impR (.tBox hT 0 (some .bot) dBot)⟩

/-- Cut-free Fig. 5 derivation of `◇⊤` whenever `L.hasEffectiveP = true`. -/
theorem wSeq_axPDia_of_hasEffectiveP (hP : L.hasEffectiveP = true) :
    WSeqProvable L 0 (some (Form.dia (Form.top : Form Atm))) := by
  cases hT : L.hasT
  · cases hC : L.hasC
    · exact ⟨.pDia (hasRuleP_of_hasEffectiveP_not_T_not_C hP hT hC) 0 wSeq_top⟩
    · have hd := hasD_of_hasEffectiveP_not_T_hasC hP hT hC
      simpa using ⟨WSeqDeriv.cdRule hC hd 0 0 wSeq_top⟩
  · exact ⟨.tDia hT 0 wSeq_top⟩

end Fig5Axioms

end Papers.arxiv_2210_09937
