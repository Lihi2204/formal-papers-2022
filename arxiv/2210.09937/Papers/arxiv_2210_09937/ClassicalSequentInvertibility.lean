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

import Mathlib.Data.Multiset.ZeroCons

/-!
# Height-Preserving Invertibility for Classical G3 Modal Sequent Calculi

Height-preserving invertibility lemmas for all propositional left and right binary rules in the
classical G3-style sequent calculi `CSeqDeriv` (`arXiv:2210.09937`, Sec. 2).

## Main declarations

- `Papers.arxiv_2210_09937.CSeqDeriv.hp_inv_andL`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_inv_orL`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_inv_impL`: height-preserving left propositional
  invertibility.
- `Papers.arxiv_2210_09937.CSeqDeriv.hp_inv_orR`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_inv_andR`,
  `Papers.arxiv_2210_09937.CSeqDeriv.hp_inv_impR`: height-preserving right propositional
  invertibility.

## Source correspondence

- Height-preserving invertibility of propositional rules for `G_L` (Sec. 2):
  `CSeqDeriv.hp_inv_andL`, `CSeqDeriv.hp_inv_orL`, `CSeqDeriv.hp_inv_impL`,
  `CSeqDeriv.hp_inv_orR`, `CSeqDeriv.hp_inv_andR`, `CSeqDeriv.hp_inv_impR`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

namespace CSeqDeriv

section Invertibility

variable {Atm : Type u} {L : ModalSystem}

private lemma multiset_cons_eq_other {α : Type u} [DecidableEq α] {x y : α} {s t : Multiset α}
    (h : x ::ₘ s = y ::ₘ t) (hne : x ≠ y) :
    s = y ::ₘ t.erase x ∧ x ∈ t := by
  have hx : x ∈ y ::ₘ t := h ▸ Multiset.mem_cons_self x s
  have hxt : x ∈ t := (Multiset.mem_cons.mp hx).resolve_left hne
  have hs : (x ::ₘ s).erase x = (y ::ₘ t).erase x := congrArg (·.erase x) h
  rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ hne.symm] at hs
  exact ⟨hs, hxt⟩

private lemma multiset_two_cons_eq {α : Type u} [DecidableEq α] {x y z : α}
    {s t : Multiset α} (h : x ::ₘ s = y ::ₘ z ::ₘ t) (hxy : x ≠ y) (hxz : x ≠ z) :
    s = y ::ₘ z ::ₘ t.erase x ∧ x ∈ t := by
  have hx : x ∈ y ::ₘ z ::ₘ t := h ▸ Multiset.mem_cons_self x s
  rcases Multiset.mem_cons.mp hx with rfl | hx1
  · exact absurd rfl hxy
  · rcases Multiset.mem_cons.mp hx1 with rfl | hxt
    · exact absurd rfl hxz
    · have he := congrArg (·.erase x) h
      rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ hxy.symm,
        Multiset.erase_cons_tail _ hxz.symm] at he
      exact ⟨he, hxt⟩

private lemma multiset_cons_eq_add_not_mem [DecidableEq Atm] {X : Form Atm}
    {Γ s Γ' : Multiset (Form Atm)} (h : X ::ₘ Γ = s + Γ') (hns : X ∉ s) :
    X ∈ Γ' ∧ Γ = s + Γ'.erase X := by
  have hx : X ∈ s + Γ' := h ▸ Multiset.mem_cons_self X Γ
  have hx' : X ∈ Γ' := (Multiset.mem_add.mp hx).resolve_left hns
  have he := congrArg (·.erase X) h
  rw [Multiset.erase_cons_head, Multiset.erase_add_right_pos _ hx'] at he
  exact ⟨hx', he⟩

private lemma multiset_cons_eq_cons_add_not_mem [DecidableEq Atm] {X y : Form Atm}
    {Γ s Γ' : Multiset (Form Atm)} (h : X ::ₘ Γ = y ::ₘ (s + Γ')) (hne : X ≠ y)
    (hns : X ∉ s) :
    X ∈ Γ' ∧ Γ = y ::ₘ (s + Γ'.erase X) := by
  obtain ⟨hs, hx⟩ := multiset_cons_eq_other h hne
  have hx' : X ∈ Γ' := (Multiset.mem_add.mp hx).resolve_left hns
  rw [Multiset.erase_add_right_pos _ hx'] at hs
  exact ⟨hx', hs⟩

private lemma multiset_cons_eq_two_cons_add_not_mem [DecidableEq Atm] {X y z : Form Atm}
    {Γ s Γ' : Multiset (Form Atm)} (h : X ::ₘ Γ = y ::ₘ z ::ₘ (s + Γ'))
    (hxy : X ≠ y) (hxz : X ≠ z) (hns : X ∉ s) :
    X ∈ Γ' ∧ Γ = y ::ₘ z ::ₘ (s + Γ'.erase X) := by
  obtain ⟨hs, hx⟩ := multiset_two_cons_eq h hxy hxz
  have hx' : X ∈ Γ' := (Multiset.mem_add.mp hx).resolve_left hns
  rw [Multiset.erase_add_right_pos _ hx'] at hs
  exact ⟨hx', hs⟩

private abbrev IsPropBin {Atm : Type u} : Form Atm → Prop
  | .and _ _ | .or _ _ | .imp _ _ => True
  | _ => False

private lemma not_mem_boxMultiset_of_isPropBin {X : Form Atm} (hX : IsPropBin X)
    {Γ₀ : Multiset (Form Atm)} : X ∉ boxMultiset Γ₀ := by
  intro hm; obtain ⟨_, _, rfl⟩ := mem_boxMultiset.mp hm; exact hX

private lemma not_mem_diaMultiset_of_isPropBin {X : Form Atm} (hX : IsPropBin X)
    {Δ₀ : Multiset (Form Atm)} : X ∉ diaMultiset Δ₀ := by
  intro hm; obtain ⟨_, _, rfl⟩ := mem_diaMultiset.mp hm; exact hX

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

private lemma inv_left_drop {n : ℕ} {Γ Δ : Multiset (Form Atm)} {X : Form Atm}
    (h : CSeqProvableH L n Γ Δ) :
    (∀ A B, X = A.and B → CSeqProvableH L n (A ::ₘ B ::ₘ Γ) Δ) ∧
    (∀ A B, X = A.or B → CSeqProvableH L n (A ::ₘ Γ) Δ ∧ CSeqProvableH L n (B ::ₘ Γ) Δ) ∧
    (∀ A B, X = A.imp B → CSeqProvableH L n Γ (A ::ₘ Δ) ∧ CSeqProvableH L n (B ::ₘ Γ) Δ) :=
  ⟨fun A B _ ↦ hp_LwkH A (hp_LwkH B h),
   fun A B _ ↦ ⟨hp_LwkH A h, hp_LwkH B h⟩,
   fun A B _ ↦ ⟨hp_RwkH A h, hp_LwkH B h⟩⟩

private lemma inv_right_drop {n : ℕ} {Γ Δ : Multiset (Form Atm)} {X : Form Atm}
    (h : CSeqProvableH L n Γ Δ) :
    (∀ A B, X = A.or B → CSeqProvableH L n Γ (A ::ₘ B ::ₘ Δ)) ∧
    (∀ A B, X = A.and B → CSeqProvableH L n Γ (A ::ₘ Δ) ∧ CSeqProvableH L n Γ (B ::ₘ Δ)) ∧
    (∀ A B, X = A.imp B → CSeqProvableH L n (A ::ₘ Γ) (B ::ₘ Δ)) :=
  ⟨fun A B _ ↦ hp_RwkH A (hp_RwkH B h),
   fun A B _ ↦ ⟨hp_RwkH A h, hp_RwkH B h⟩,
   fun A B _ ↦ hp_LwkH A (hp_RwkH B h)⟩

private lemma hp_inv_left_aux :
    ∀ n : ℕ, ∀ {Γ Δ : Multiset (Form Atm)} {X : Form Atm},
      IsPropBin X → CSeqProvableH L n (X ::ₘ Γ) Δ →
      (∀ A B, X = A.and B → CSeqProvableH L n (A ::ₘ B ::ₘ Γ) Δ) ∧
      (∀ A B, X = A.or B → CSeqProvableH L n (A ::ₘ Γ) Δ ∧ CSeqProvableH L n (B ::ₘ Γ) Δ) ∧
      (∀ A B, X = A.imp B → CSeqProvableH L n Γ (A ::ₘ Δ) ∧ CSeqProvableH L n (B ::ₘ Γ) Δ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro Γ Δ X hbin ⟨d, hd⟩
    generalize hΓ₀ : X ::ₘ Γ = Γ₀ at d
    cases d with
    | init Γ' Δ' p => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1 (.init (Γ'.erase X) Δ' p) le_rfl)
    | botL Γ' Δ' => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1 (.botL (Γ'.erase X) Δ) le_rfl)
    | impL _ _ | impR _ | andR _ _ | andL _ | orR _ | orL _ _
    | mBox _ _ _ _ | mDia _ _ _ _ | dualAndM _ _ _ _ | dualOrM _ _ _ _
    | cBox _ _ _ _ _ _ _ | cDia _ _ _ _ _ _ _ | dualAndC _ _ _ _ _ _
    | dualOrC _ _ _ _ _ _ | kBox _ _ _ _ _ _ _ | kDia _ _ _ _ _ _ _
    | nBox _ _ _ _ _ | nDia _ _ _ _ _ | pBox _ _ _ _ | pDia _ _ _ _
    | dRule _ _ _ _ _ | dBox _ _ _ _ _ | dDia _ _ _ _ _ | cdRule _ _ _ _ _ _ _
    | tBox _ _ _ _ | tDia _ _ _ _ => simp at hd
  | succ m ih =>
    intro Γ Δ X hbin ⟨d, hd⟩
    generalize hΓ₀ : X ::ₘ Γ = Γ₀ at d
    cases d with
    | init Γ' Δ' p => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.init (Γ'.erase X) Δ' p) (Nat.zero_le _))
    | botL Γ' Δ' => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.botL (Γ'.erase X) Δ) (Nat.zero_le _))
    | mBox hnc Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.mBox hnc (Γ'.erase X) Δ' d₀) hd)
    | mDia hnc Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.mDia hnc (Γ'.erase X) Δ' d₀) hd)
    | dualAndM hnc Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_two_cons_eq hΓ₀ (by rintro rfl; exact hbin) (by rintro rfl; exact hbin)).1
        (.dualAndM hnc (Γ'.erase X) Δ d₀) hd)
    | dualOrM hnc Γ' Δ' d₀ => exact inv_left_drop ⟨.dualOrM hnc Γ Δ' d₀, hd⟩
    | cBox hc hnn Γ₁ Γ' Δ₀ Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_cons_add_not_mem hΓ₀ (by rintro rfl; exact hbin)
          (not_mem_boxMultiset_of_isPropBin hbin)).2
        (.cBox hc hnn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) hd)
    | cDia hc hnn Γ₁ Γ' Δ₀ Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_cons_add_not_mem hΓ₀ (by rintro rfl; exact hbin)
          (not_mem_boxMultiset_of_isPropBin hbin)).2
        (.cDia hc hnn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) hd)
    | dualAndC hc hnn Γ₁ Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_two_cons_add_not_mem hΓ₀ (by rintro rfl; exact hbin)
          (by rintro rfl; exact hbin) (not_mem_boxMultiset_of_isPropBin hbin)).2
        (.dualAndC hc hnn Γ₁ (Γ'.erase X) Δ d₀) hd)
    | dualOrC hc hnn Γ' Δ₀ Δ' d₀ => exact inv_left_drop ⟨.dualOrC hc hnn Γ Δ₀ Δ' d₀, hd⟩
    | kBox hc hn Γ₁ Γ' Δ₀ Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_add_not_mem hΓ₀ (not_mem_boxMultiset_of_isPropBin hbin)).2
        (.kBox hc hn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) hd)
    | kDia hc hn Γ₁ Γ' Δ₀ Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_cons_add_not_mem hΓ₀ (by rintro rfl; exact hbin)
          (not_mem_boxMultiset_of_isPropBin hbin)).2
        (.kDia hc hn Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) hd)
    | nBox hnc hn Γ' Δ' d₀ => exact inv_left_drop ⟨.nBox hnc hn Γ Δ' d₀, hd⟩
    | nDia hnc hn Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.nDia hnc hn (Γ'.erase X) Δ d₀) hd)
    | pBox hp Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.pBox hp (Γ'.erase X) Δ d₀) hd)
    | pDia hp Γ' Δ' d₀ => exact inv_left_drop ⟨.pDia hp Γ Δ' d₀, hd⟩
    | dRule hnc hd' Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)).1
        (.dRule hnc hd' (Γ'.erase X) Δ' d₀) hd)
    | dBox hnc hd' Γ' Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_two_cons_eq hΓ₀ (by rintro rfl; exact hbin) (by rintro rfl; exact hbin)).1
        (.dBox hnc hd' (Γ'.erase X) Δ d₀) hd)
    | dDia hnc hd' Γ' Δ' d₀ => exact inv_left_drop ⟨.dDia hnc hd' Γ Δ' d₀, hd⟩
    | cdRule hc hd' Γ₁ Γ' Δ₀ Δ' d₀ => exact inv_left_drop (mkProvableH_L
        (multiset_cons_eq_add_not_mem hΓ₀ (not_mem_boxMultiset_of_isPropBin hbin)).2
        (.cdRule hc hd' Γ₁ (Γ'.erase X) Δ₀ Δ' d₀) hd)
    | impL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_impL, Nat.add_le_add_iff_right, max_le_iff] at hd
      by_cases hEq : C.imp D = X
      · subst hEq
        have hΓ' : Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        refine ⟨fun _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h), fun A B h ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Form.imp.inj h
        exact ⟨⟨d₁, hd.1.trans (Nat.le_succ m)⟩, ⟨d₂, hd.2.trans (Nat.le_succ m)⟩⟩
      · obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΓ₀ (Ne.symm hEq)
        have ih1 := ih hbin (by rw [Multiset.cons_erase hx]; exact ⟨d₁, hd.1⟩)
        have ih2 := ih hbin (by rw [Multiset.cons_swap, Multiset.cons_erase hx]; exact ⟨d₂, hd.2⟩)
        refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
        · obtain ⟨d₁', h₁'⟩ := ih1.1 A B hX
          have r2 := ih2.1 A B hX; rw [← multiset_cons2_swap1 D A B] at r2
          obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, ← multiset_cons2_swap1])
            (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · obtain ⟨d₁', h₁'⟩ := (ih1.2.1 A B hX).1
          have r2 := (ih2.2.1 A B hX).1; rw [Multiset.cons_swap A D] at r2
          obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
            (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · obtain ⟨d₁', h₁'⟩ := (ih1.2.1 A B hX).2
          have r2 := (ih2.2.1 A B hX).2; rw [Multiset.cons_swap B D] at r2
          obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
            (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := (ih1.2.2 A B hX).1; rw [Multiset.cons_swap A C] at r1
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := (ih2.2.2 A B hX).1
          exact mkProvableH_L hs (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · obtain ⟨d₁', h₁'⟩ := (ih1.2.2 A B hX).2
          have r2 := (ih2.2.2 A B hX).2; rw [Multiset.cons_swap B D] at r2
          obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
            (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
    | impR d₀ =>
      rename_i Δ' C D
      simp only [height_impR, Nat.add_le_add_iff_right] at hd
      have ih0 := ih hbin (by rw [Multiset.cons_swap, hΓ₀]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
      · have r0 := ih0.1 A B hX; rw [← multiset_cons2_swap1 C A B] at r0
        obtain ⟨d₀', h₀'⟩ := r0; exact ⟨.impR d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := (ih0.2.1 A B hX).1; rw [Multiset.cons_swap A C] at r0
        obtain ⟨d₀', h₀'⟩ := r0; exact ⟨.impR d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := (ih0.2.1 A B hX).2; rw [Multiset.cons_swap B C] at r0
        obtain ⟨d₀', h₀'⟩ := r0; exact ⟨.impR d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := (ih0.2.2 A B hX).1; rw [Multiset.cons_swap A D] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (Multiset.cons_swap A (C.imp D) Δ') (.impR d₀') (Nat.succ_le_succ h₀')
      · have r0 := (ih0.2.2 A B hX).2; rw [Multiset.cons_swap B C] at r0
        obtain ⟨d₀', h₀'⟩ := r0; exact ⟨.impR d₀', Nat.succ_le_succ h₀'⟩
    | andR d₁ d₂ =>
      rename_i Δ' C D
      simp only [height_andR, Nat.add_le_add_iff_right, max_le_iff] at hd
      have ih1 := ih hbin (by rw [hΓ₀]; exact ⟨d₁, hd.1⟩)
      have ih2 := ih hbin (by rw [hΓ₀]; exact ⟨d₂, hd.2⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨d₁', h₁'⟩ := ih1.1 A B hX; obtain ⟨d₂', h₂'⟩ := ih2.1 A B hX
        exact ⟨.andR d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · obtain ⟨d₁', h₁'⟩ := (ih1.2.1 A B hX).1; obtain ⟨d₂', h₂'⟩ := (ih2.2.1 A B hX).1
        exact ⟨.andR d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · obtain ⟨d₁', h₁'⟩ := (ih1.2.1 A B hX).2; obtain ⟨d₂', h₂'⟩ := (ih2.2.1 A B hX).2
        exact ⟨.andR d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · have r1 := (ih1.2.2 A B hX).1; rw [Multiset.cons_swap A C] at r1
        have r2 := (ih2.2.2 A B hX).1; rw [Multiset.cons_swap A D] at r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvableH_R (Multiset.cons_swap A (C.and D) Δ')
          (.andR d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
      · obtain ⟨d₁', h₁'⟩ := (ih1.2.2 A B hX).2; obtain ⟨d₂', h₂'⟩ := (ih2.2.2 A B hX).2
        exact ⟨.andR d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
    | andL d₀ =>
      rename_i Γ' C D
      simp only [height_andL, Nat.add_le_add_iff_right] at hd
      by_cases hEq : C.and D = X
      · subst hEq
        have hΓ' : Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        refine ⟨fun A B h ↦ ?_, fun _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h)⟩
        obtain ⟨rfl, rfl⟩ := Form.and.inj h
        exact ⟨d₀, hd.trans (Nat.le_succ m)⟩
      · obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΓ₀ (Ne.symm hEq)
        have ih0 := ih hbin (by
          rw [Multiset.cons_swap X C, Multiset.cons_swap X D, Multiset.cons_erase hx]
          exact ⟨d₀, hd⟩)
        refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
        · have r0 := ih0.1 A B hX; rw [multiset_cons2_swap2] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L (by rw [hs, ← multiset_cons2_swap1])
            (.andL d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.1 A B hX).1; rw [multiset_cons2_swap1] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap]) (.andL d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.1 A B hX).2; rw [multiset_cons2_swap1] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap]) (.andL d₀') (Nat.succ_le_succ h₀')
        · obtain ⟨d₀', h₀'⟩ := (ih0.2.2 A B hX).1
          exact mkProvableH_L hs (.andL d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.2 A B hX).2; rw [multiset_cons2_swap1] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap]) (.andL d₀') (Nat.succ_le_succ h₀')
    | orR d₀ =>
      rename_i Δ' C D
      simp only [height_orR, Nat.add_le_add_iff_right] at hd
      have ih0 := ih hbin (by rw [hΓ₀]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨d₀', h₀'⟩ := ih0.1 A B hX; exact ⟨.orR d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).1; exact ⟨.orR d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).2; exact ⟨.orR d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := (ih0.2.2 A B hX).1; rw [multiset_cons2_swap1 A C D] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (Multiset.cons_swap A (C.or D) Δ') (.orR d₀') (Nat.succ_le_succ h₀')
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.2 A B hX).2; exact ⟨.orR d₀', Nat.succ_le_succ h₀'⟩
    | orL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_orL, Nat.add_le_add_iff_right, max_le_iff] at hd
      by_cases hEq : C.or D = X
      · subst hEq
        have hΓ' : Γ = Γ' := (Multiset.cons_inj_right _).mp hΓ₀
        subst hΓ'
        refine ⟨fun _ _ h ↦ (nomatch h), fun A B h ↦ ?_, fun _ _ h ↦ (nomatch h)⟩
        obtain ⟨rfl, rfl⟩ := Form.or.inj h
        exact ⟨⟨d₁, hd.1.trans (Nat.le_succ m)⟩, ⟨d₂, hd.2.trans (Nat.le_succ m)⟩⟩
      · obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΓ₀ (Ne.symm hEq)
        have ih1 := ih hbin (by rw [Multiset.cons_swap, Multiset.cons_erase hx]; exact ⟨d₁, hd.1⟩)
        have ih2 := ih hbin (by rw [Multiset.cons_swap, Multiset.cons_erase hx]; exact ⟨d₂, hd.2⟩)
        refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
        · have r1 := ih1.1 A B hX; rw [← multiset_cons2_swap1 C A B] at r1
          have r2 := ih2.1 A B hX; rw [← multiset_cons2_swap1 D A B] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, ← multiset_cons2_swap1])
            (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := (ih1.2.1 A B hX).1; rw [Multiset.cons_swap A C] at r1
          have r2 := (ih2.2.1 A B hX).1; rw [Multiset.cons_swap A D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
            (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := (ih1.2.1 A B hX).2; rw [Multiset.cons_swap B C] at r1
          have r2 := (ih2.2.1 A B hX).2; rw [Multiset.cons_swap B D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
            (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · obtain ⟨d₁', h₁'⟩ := (ih1.2.2 A B hX).1; obtain ⟨d₂', h₂'⟩ := (ih2.2.2 A B hX).1
          exact mkProvableH_L hs (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := (ih1.2.2 A B hX).2; rw [Multiset.cons_swap B C] at r1
          have r2 := (ih2.2.2 A B hX).2; rw [Multiset.cons_swap B D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
            (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
    | tBox ht Γ' Δ₀ d₀ =>
      rename_i C
      simp only [height_tBox, Nat.add_le_add_iff_right] at hd
      obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΓ₀ (by rintro rfl; exact hbin)
      have ih0 := ih hbin (by
        rw [multiset_cons2_swap1, Multiset.cons_erase hx]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
      · have r0 := ih0.1 A B hX; rw [multiset_cons2_swap2] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_L (by rw [hs, ← multiset_cons2_swap1])
          (.tBox ht _ Δ d₀') (Nat.succ_le_succ h₀')
      · have r0 := (ih0.2.1 A B hX).1; rw [multiset_cons2_swap1] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
          (.tBox ht _ Δ d₀') (Nat.succ_le_succ h₀')
      · have r0 := (ih0.2.1 A B hX).2; rw [multiset_cons2_swap1] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
          (.tBox ht _ Δ d₀') (Nat.succ_le_succ h₀')
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.2 A B hX).1
        exact mkProvableH_L hs (.tBox ht _ _ d₀') (Nat.succ_le_succ h₀')
      · have r0 := (ih0.2.2 A B hX).2; rw [multiset_cons2_swap1] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_L (by rw [hs, Multiset.cons_swap])
          (.tBox ht _ Δ d₀') (Nat.succ_le_succ h₀')
    | tDia ht Γ₀' Δ' d₀ =>
      rename_i C
      simp only [height_tDia, Nat.add_le_add_iff_right] at hd
      have ih0 := ih hbin (by rw [hΓ₀]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨d₀', h₀'⟩ := ih0.1 A B hX; exact ⟨.tDia ht _ Δ' d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).1; exact ⟨.tDia ht _ Δ' d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).2; exact ⟨.tDia ht _ Δ' d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := (ih0.2.2 A B hX).1; rw [multiset_cons2_swap1 A (.dia C) C] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (Multiset.cons_swap A (.dia C) Δ')
          (.tDia ht Γ (A ::ₘ Δ') d₀') (Nat.succ_le_succ h₀')
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.2 A B hX).2; exact ⟨.tDia ht _ Δ' d₀', Nat.succ_le_succ h₀'⟩

/-- Height-preserving left conjunction invertibility (`G_L`). -/
theorem hp_inv_andL {n : ℕ} {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvableH L n (A.and B ::ₘ Γ) Δ) :
    CSeqProvableH L n (A ::ₘ B ::ₘ Γ) Δ :=
  (@hp_inv_left_aux Atm L n Γ Δ (A.and B) trivial h).1 A B rfl

/-- Height-preserving left disjunction invertibility (`G_L`). -/
theorem hp_inv_orL {n : ℕ} {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvableH L n (A.or B ::ₘ Γ) Δ) :
    CSeqProvableH L n (A ::ₘ Γ) Δ ∧ CSeqProvableH L n (B ::ₘ Γ) Δ :=
  (@hp_inv_left_aux Atm L n Γ Δ (A.or B) trivial h).2.1 A B rfl

/-- Height-preserving left implication invertibility (`G_L`). -/
theorem hp_inv_impL {n : ℕ} {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvableH L n (A.imp B ::ₘ Γ) Δ) :
    CSeqProvableH L n Γ (A ::ₘ Δ) ∧ CSeqProvableH L n (B ::ₘ Γ) Δ :=
  (@hp_inv_left_aux Atm L n Γ Δ (A.imp B) trivial h).2.2 A B rfl

private lemma hp_inv_right_aux :
    ∀ n : ℕ, ∀ {Γ Δ : Multiset (Form Atm)} {X : Form Atm},
      IsPropBin X → CSeqProvableH L n Γ (X ::ₘ Δ) →
      (∀ A B, X = A.or B → CSeqProvableH L n Γ (A ::ₘ B ::ₘ Δ)) ∧
      (∀ A B, X = A.and B → CSeqProvableH L n Γ (A ::ₘ Δ) ∧ CSeqProvableH L n Γ (B ::ₘ Δ)) ∧
      (∀ A B, X = A.imp B → CSeqProvableH L n (A ::ₘ Γ) (B ::ₘ Δ)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro Γ Δ X hbin ⟨d, hd⟩
    generalize hΔ₀ : X ::ₘ Δ = Δ₀ at d
    cases d with
    | init Γ' Δ' p => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1 (.init Γ' (Δ'.erase X) p) le_rfl)
    | botL Γ' Δ' => exact inv_right_drop ⟨.botL Γ' Δ, le_rfl⟩
    | impL _ _ | impR _ | andR _ _ | andL _ | orR _ | orL _ _
    | mBox _ _ _ _ | mDia _ _ _ _ | dualAndM _ _ _ _ | dualOrM _ _ _ _
    | cBox _ _ _ _ _ _ _ | cDia _ _ _ _ _ _ _ | dualAndC _ _ _ _ _ _
    | dualOrC _ _ _ _ _ _ | kBox _ _ _ _ _ _ _ | kDia _ _ _ _ _ _ _
    | nBox _ _ _ _ _ | nDia _ _ _ _ _ | pBox _ _ _ _ | pDia _ _ _ _
    | dRule _ _ _ _ _ | dBox _ _ _ _ _ | dDia _ _ _ _ _ | cdRule _ _ _ _ _ _ _
    | tBox _ _ _ _ | tDia _ _ _ _ => simp at hd
  | succ m ih =>
    intro Γ Δ X hbin ⟨d, hd⟩
    generalize hΔ₀ : X ::ₘ Δ = Δ₀ at d
    cases d with
    | init Γ' Δ' p => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1
        (.init Γ' (Δ'.erase X) p) (Nat.zero_le _))
    | botL Γ' Δ' => exact inv_right_drop ⟨.botL Γ' Δ, Nat.zero_le _⟩
    | mBox hnc Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1
        (.mBox hnc Γ' (Δ'.erase X) d₀) hd)
    | mDia hnc Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1
        (.mDia hnc Γ' (Δ'.erase X) d₀) hd)
    | dualAndM hnc Γ' Δ' d₀ => exact inv_right_drop ⟨.dualAndM hnc Γ' Δ d₀, hd⟩
    | dualOrM hnc Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_two_cons_eq hΔ₀ (by rintro rfl; exact hbin) (by rintro rfl; exact hbin)).1
        (.dualOrM hnc Γ (Δ'.erase X) d₀) hd)
    | cBox hc hnn Γ₁ Γ' Δ₁ Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_cons_add_not_mem hΔ₀ (by rintro rfl; exact hbin)
          (not_mem_diaMultiset_of_isPropBin hbin)).2
        (.cBox hc hnn Γ₁ Γ' Δ₁ (Δ'.erase X) d₀) hd)
    | cDia hc hnn Γ₁ Γ' Δ₁ Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_cons_add_not_mem hΔ₀ (by rintro rfl; exact hbin)
          (not_mem_diaMultiset_of_isPropBin hbin)).2
        (.cDia hc hnn Γ₁ Γ' Δ₁ (Δ'.erase X) d₀) hd)
    | dualAndC hc hnn Γ₁ Γ' Δ' d₀ => exact inv_right_drop ⟨.dualAndC hc hnn Γ₁ Γ' Δ d₀, hd⟩
    | dualOrC hc hnn Γ' Δ₁ Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_two_cons_add_not_mem hΔ₀ (by rintro rfl; exact hbin)
          (by rintro rfl; exact hbin) (not_mem_diaMultiset_of_isPropBin hbin)).2
        (.dualOrC hc hnn Γ Δ₁ (Δ'.erase X) d₀) hd)
    | kBox hc hn Γ₁ Γ' Δ₁ Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_cons_add_not_mem hΔ₀ (by rintro rfl; exact hbin)
          (not_mem_diaMultiset_of_isPropBin hbin)).2
        (.kBox hc hn Γ₁ Γ' Δ₁ (Δ'.erase X) d₀) hd)
    | kDia hc hn Γ₁ Γ' Δ₁ Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_add_not_mem hΔ₀ (not_mem_diaMultiset_of_isPropBin hbin)).2
        (.kDia hc hn Γ₁ Γ' Δ₁ (Δ'.erase X) d₀) hd)
    | nBox hnc hn Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1
        (.nBox hnc hn Γ (Δ'.erase X) d₀) hd)
    | nDia hnc hn Γ' Δ' d₀ => exact inv_right_drop ⟨.nDia hnc hn Γ' Δ d₀, hd⟩
    | pBox hp Γ' Δ' d₀ => exact inv_right_drop ⟨.pBox hp Γ' Δ d₀, hd⟩
    | pDia hp Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1
        (.pDia hp Γ (Δ'.erase X) d₀) hd)
    | dRule hnc hd' Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)).1
        (.dRule hnc hd' Γ' (Δ'.erase X) d₀) hd)
    | dBox hnc hd' Γ' Δ' d₀ => exact inv_right_drop ⟨.dBox hnc hd' Γ' Δ d₀, hd⟩
    | dDia hnc hd' Γ' Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_two_cons_eq hΔ₀ (by rintro rfl; exact hbin) (by rintro rfl; exact hbin)).1
        (.dDia hnc hd' Γ (Δ'.erase X) d₀) hd)
    | cdRule hc hd' Γ₁ Γ' Δ₁ Δ' d₀ => exact inv_right_drop (mkProvableH_R
        (multiset_cons_eq_add_not_mem hΔ₀ (not_mem_diaMultiset_of_isPropBin hbin)).2
        (.cdRule hc hd' Γ₁ Γ' Δ₁ (Δ'.erase X) d₀) hd)
    | impL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_impL, Nat.add_le_add_iff_right, max_le_iff] at hd
      have ih1 := ih hbin (by rw [Multiset.cons_swap, hΔ₀]; exact ⟨d₁, hd.1⟩)
      have ih2 := ih hbin (by rw [hΔ₀]; exact ⟨d₂, hd.2⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
      · have r1 := ih1.1 A B hX; rw [← multiset_cons2_swap1 C A B] at r1
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := ih2.1 A B hX
        exact ⟨.impL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · have r1 := (ih1.2.1 A B hX).1; rw [Multiset.cons_swap A C] at r1
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := (ih2.2.1 A B hX).1
        exact ⟨.impL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · have r1 := (ih1.2.1 A B hX).2; rw [Multiset.cons_swap B C] at r1
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := (ih2.2.1 A B hX).2
        exact ⟨.impL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · have r1 := ih1.2.2 A B hX; rw [Multiset.cons_swap B C] at r1
        have r2 := ih2.2.2 A B hX; rw [Multiset.cons_swap A D] at r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvableH_L (Multiset.cons_swap A (C.imp D) Γ')
          (.impL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
    | impR d₀ =>
      rename_i Δ' C D
      simp only [height_impR, Nat.add_le_add_iff_right] at hd
      by_cases hEq : C.imp D = X
      · subst hEq
        have hΔ' : Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
        subst hΔ'
        refine ⟨fun _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h), fun A B h ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Form.imp.inj h
        exact ⟨d₀, hd.trans (Nat.le_succ m)⟩
      · obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΔ₀ (Ne.symm hEq)
        have ih0 := ih hbin (by
          rw [Multiset.cons_swap X D, Multiset.cons_erase hx]; exact ⟨d₀, hd⟩)
        refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
        · have r0 := ih0.1 A B hX; rw [← multiset_cons2_swap1 D A B] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, ← multiset_cons2_swap1])
            (.impR d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.1 A B hX).1; rw [Multiset.cons_swap A D] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap]) (.impR d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.1 A B hX).2; rw [Multiset.cons_swap B D] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap]) (.impR d₀') (Nat.succ_le_succ h₀')
        · have r0 := ih0.2.2 A B hX
          rw [Multiset.cons_swap A C, Multiset.cons_swap B D] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap]) (.impR d₀') (Nat.succ_le_succ h₀')
    | andR d₁ d₂ =>
      rename_i Δ' C D
      simp only [height_andR, Nat.add_le_add_iff_right, max_le_iff] at hd
      by_cases hEq : C.and D = X
      · subst hEq
        have hΔ' : Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
        subst hΔ'
        refine ⟨fun _ _ h ↦ (nomatch h), fun A B h ↦ ?_, fun _ _ h ↦ (nomatch h)⟩
        obtain ⟨rfl, rfl⟩ := Form.and.inj h
        exact ⟨⟨d₁, hd.1.trans (Nat.le_succ m)⟩, ⟨d₂, hd.2.trans (Nat.le_succ m)⟩⟩
      · obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΔ₀ (Ne.symm hEq)
        have ih1 := ih hbin (by rw [Multiset.cons_swap, Multiset.cons_erase hx]; exact ⟨d₁, hd.1⟩)
        have ih2 := ih hbin (by rw [Multiset.cons_swap, Multiset.cons_erase hx]; exact ⟨d₂, hd.2⟩)
        refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
        · have r1 := ih1.1 A B hX; rw [← multiset_cons2_swap1 C A B] at r1
          have r2 := ih2.1 A B hX; rw [← multiset_cons2_swap1 D A B] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_R (by rw [hs, ← multiset_cons2_swap1])
            (.andR d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := (ih1.2.1 A B hX).1; rw [Multiset.cons_swap A C] at r1
          have r2 := (ih2.2.1 A B hX).1; rw [Multiset.cons_swap A D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap])
            (.andR d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := (ih1.2.1 A B hX).2; rw [Multiset.cons_swap B C] at r1
          have r2 := (ih2.2.1 A B hX).2; rw [Multiset.cons_swap B D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap])
            (.andR d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
        · have r1 := ih1.2.2 A B hX; rw [Multiset.cons_swap B C] at r1
          have r2 := ih2.2.2 A B hX; rw [Multiset.cons_swap B D] at r2
          obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap])
            (.andR d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
    | andL d₀ =>
      rename_i Γ' C D
      simp only [height_andL, Nat.add_le_add_iff_right] at hd
      have ih0 := ih hbin (by rw [hΔ₀]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
      · obtain ⟨d₀', h₀'⟩ := ih0.1 A B hX; exact ⟨.andL d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).1; exact ⟨.andL d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).2; exact ⟨.andL d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := ih0.2.2 A B hX; rw [multiset_cons2_swap1 A C D] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_L (Multiset.cons_swap A (C.and D) Γ') (.andL d₀') (Nat.succ_le_succ h₀')
    | orR d₀ =>
      rename_i Δ' C D
      simp only [height_orR, Nat.add_le_add_iff_right] at hd
      by_cases hEq : C.or D = X
      · subst hEq
        have hΔ' : Δ = Δ' := (Multiset.cons_inj_right _).mp hΔ₀
        subst hΔ'
        refine ⟨fun A B h ↦ ?_, fun _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h)⟩
        obtain ⟨rfl, rfl⟩ := Form.or.inj h
        exact ⟨d₀, hd.trans (Nat.le_succ m)⟩
      · obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΔ₀ (Ne.symm hEq)
        have ih0 := ih hbin (by
          rw [multiset_cons2_swap1, Multiset.cons_erase hx]; exact ⟨d₀, hd⟩)
        refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
        · have r0 := ih0.1 A B hX; rw [multiset_cons2_swap2] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, ← multiset_cons2_swap1])
            (.orR d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.1 A B hX).1; rw [multiset_cons2_swap1] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap]) (.orR d₀') (Nat.succ_le_succ h₀')
        · have r0 := (ih0.2.1 A B hX).2; rw [multiset_cons2_swap1] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap]) (.orR d₀') (Nat.succ_le_succ h₀')
        · have r0 := ih0.2.2 A B hX; rw [multiset_cons2_swap1] at r0
          obtain ⟨d₀', h₀'⟩ := r0
          exact mkProvableH_R (by rw [hs, Multiset.cons_swap]) (.orR d₀') (Nat.succ_le_succ h₀')
    | orL d₁ d₂ =>
      rename_i Γ' C D
      simp only [height_orL, Nat.add_le_add_iff_right, max_le_iff] at hd
      have ih1 := ih hbin (by rw [hΔ₀]; exact ⟨d₁, hd.1⟩)
      have ih2 := ih hbin (by rw [hΔ₀]; exact ⟨d₂, hd.2⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
      · obtain ⟨d₁', h₁'⟩ := ih1.1 A B hX; obtain ⟨d₂', h₂'⟩ := ih2.1 A B hX
        exact ⟨.orL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · obtain ⟨d₁', h₁'⟩ := (ih1.2.1 A B hX).1; obtain ⟨d₂', h₂'⟩ := (ih2.2.1 A B hX).1
        exact ⟨.orL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · obtain ⟨d₁', h₁'⟩ := (ih1.2.1 A B hX).2; obtain ⟨d₂', h₂'⟩ := (ih2.2.1 A B hX).2
        exact ⟨.orL d₁' d₂', Nat.succ_le_succ (max_le h₁' h₂')⟩
      · have r1 := ih1.2.2 A B hX; rw [Multiset.cons_swap A C] at r1
        have r2 := ih2.2.2 A B hX; rw [Multiset.cons_swap A D] at r2
        obtain ⟨d₁', h₁'⟩ := r1; obtain ⟨d₂', h₂'⟩ := r2
        exact mkProvableH_L (Multiset.cons_swap A (C.or D) Γ')
          (.orL d₁' d₂') (Nat.succ_le_succ (max_le h₁' h₂'))
    | tBox ht Γ' Δ₀' d₀ =>
      rename_i C
      simp only [height_tBox, Nat.add_le_add_iff_right] at hd
      have ih0 := ih hbin (by rw [hΔ₀]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
      · obtain ⟨d₀', h₀'⟩ := ih0.1 A B hX; exact ⟨.tBox ht _ _ d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).1; exact ⟨.tBox ht _ _ d₀', Nat.succ_le_succ h₀'⟩
      · obtain ⟨d₀', h₀'⟩ := (ih0.2.1 A B hX).2; exact ⟨.tBox ht _ _ d₀', Nat.succ_le_succ h₀'⟩
      · have r0 := ih0.2.2 A B hX; rw [multiset_cons2_swap1 A (.box C) C] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_L (Multiset.cons_swap A (.box C) Γ')
          (.tBox ht _ _ d₀') (Nat.succ_le_succ h₀')
    | tDia ht Γ₀' Δ' d₀ =>
      rename_i C
      simp only [height_tDia, Nat.add_le_add_iff_right] at hd
      obtain ⟨hs, hx⟩ := multiset_cons_eq_other hΔ₀ (by rintro rfl; exact hbin)
      have ih0 := ih hbin (by
        rw [multiset_cons2_swap1, Multiset.cons_erase hx]; exact ⟨d₀, hd⟩)
      refine ⟨fun A B hX ↦ ?_, fun A B hX ↦ ⟨?_, ?_⟩, fun A B hX ↦ ?_⟩
      · have r0 := ih0.1 A B hX; rw [multiset_cons2_swap2] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (by rw [hs, ← multiset_cons2_swap1])
          (.tDia ht Γ _ d₀') (Nat.succ_le_succ h₀')
      · have r0 := (ih0.2.1 A B hX).1; rw [multiset_cons2_swap1] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (by rw [hs, Multiset.cons_swap])
          (.tDia ht Γ _ d₀') (Nat.succ_le_succ h₀')
      · have r0 := (ih0.2.1 A B hX).2; rw [multiset_cons2_swap1] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (by rw [hs, Multiset.cons_swap])
          (.tDia ht Γ _ d₀') (Nat.succ_le_succ h₀')
      · have r0 := ih0.2.2 A B hX; rw [multiset_cons2_swap1] at r0
        obtain ⟨d₀', h₀'⟩ := r0
        exact mkProvableH_R (by rw [hs, Multiset.cons_swap])
          (.tDia ht _ _ d₀') (Nat.succ_le_succ h₀')

/-- Height-preserving right disjunction invertibility (`G_L`). -/
theorem hp_inv_orR {n : ℕ} {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvableH L n Γ (A.or B ::ₘ Δ)) :
    CSeqProvableH L n Γ (A ::ₘ B ::ₘ Δ) :=
  (@hp_inv_right_aux Atm L n Γ Δ (A.or B) trivial h).1 A B rfl

/-- Height-preserving right conjunction invertibility (`G_L`). -/
theorem hp_inv_andR {n : ℕ} {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvableH L n Γ (A.and B ::ₘ Δ)) :
    CSeqProvableH L n Γ (A ::ₘ Δ) ∧ CSeqProvableH L n Γ (B ::ₘ Δ) :=
  (@hp_inv_right_aux Atm L n Γ Δ (A.and B) trivial h).2.1 A B rfl

/-- Height-preserving right implication invertibility (`G_L`). -/
theorem hp_inv_impR {n : ℕ} {Γ Δ : Multiset (Form Atm)} {A B : Form Atm}
    (h : CSeqProvableH L n Γ (A.imp B ::ₘ Δ)) :
    CSeqProvableH L n (A ::ₘ Γ) (B ::ₘ Δ) :=
  (@hp_inv_right_aux Atm L n Γ Δ (A.imp B) trivial h).2.2 A B rfl

end Invertibility

end CSeqDeriv

end Papers.arxiv_2210_09937
