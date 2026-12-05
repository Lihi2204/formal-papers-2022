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

import Papers.arxiv_2210_09937.Propositional
import Papers.arxiv_2210_09937.ConstructiveSequentContraction
import Papers.arxiv_2210_09937.ConstructiveSequentCut
import Mathlib.Data.Multiset.ZeroCons

/-!
# Equivalence Between Constructive Sequent Calculi and Hilbert Systems

Equivalence between the single-succedent G3-style sequent calculi `WSeqProvable` (`G_{WL}`) and
the constructive Hilbert systems `WLProvable` (`WL`) for all fourteen Wijesekera-style modal
logics (`arXiv:2210.09937`, Sec. 3.1, `th:eq seq ax`).

## Main declarations

- `Papers.arxiv_2210_09937.wSeqProvable_iff_conjMultiset_imp_optDisj`:
  `WSeqProvable L Γ Δ ↔ WLProvable L ((conjMultiset Γ).imp (optDisj Δ))`.
- `Papers.arxiv_2210_09937.wSeqProvable_iff_wlProvable`:
  `WSeqProvable L Γ Δ ↔ WLProvable L (seqFormula Γ Δ)`.
- `Papers.arxiv_2210_09937.wSeqProvable_nil_some_iff`:
  `WSeqProvable L 0 (some A) ↔ WLProvable L A`.
- `Papers.arxiv_2210_09937.wSeqProvable_singleton_some_iff`:
  `WSeqProvable L {A} (some B) ↔ WLProvable L (A.imp B)`.

## Source correspondence

- Equivalence between `G_{WL}` and `WL` (`th:eq seq ax`, Sec. 3.1):
  `wSeqProvable_iff_conjMultiset_imp_optDisj`, `wSeqProvable_iff_wlProvable`,
  `wSeqProvable_nil_some_iff`, `wSeqProvable_singleton_some_iff`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Backward Direction: Hilbert Provability to Sequent Provability -/

section HilbertToSequent

variable {Atm : Type u} {L : ModalSystem}

private lemma wSeq_id_mem {Γ : Multiset (Form Atm)} {A : Form Atm} (h : A ∈ Γ) :
    WSeqProvable L Γ (some A) :=
  WSeqProvable.wk_of_subset (fun _ hx ↦ (Multiset.mem_singleton.mp hx) ▸ h)
    (WSeqDeriv.init_general A)

private lemma wSeq_imp_elim (A B : Form Atm) : WSeqProvable L (A.imp B ::ₘ {A}) (some B) := by
  obtain ⟨d₁⟩ := wSeq_id_mem (L := L) (Γ := A.imp B ::ₘ {A}) (A := A) (by simp)
  obtain ⟨d₂⟩ := wSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (A := B) (by simp)
  exact ⟨.impL d₁ d₂⟩

private lemma wSeq_mp {Γ : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : WSeqProvable L Γ (some (A.imp B))) (h₂ : WSeqProvable L Γ (some A)) :
    WSeqProvable L Γ (some B) := by
  have h₁' : WSeqProvable L (A ::ₘ Γ) (some B) := by
    rw [← Multiset.singleton_add, Multiset.add_comm]
    exact WSeqProvable.cut (A.imp B) h₁ (wSeq_imp_elim A B)
  have h₂' : WSeqProvable L (Γ + Γ + 0) (some B) := by
    simpa using WSeqProvable.cut A h₂ h₁'
  simpa using WSeqProvable.ctrL_add h₂'

private lemma hasEffectiveP_of_hasDirectP {L : ModalSystem} (h : L.hasDirectP = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd h (by decide) | decide

private lemma wlProvable_to_wSeqProvable {A : Form Atm} (h : WLProvable L A) :
    WSeqProvable L 0 (some A) := by
  induction h with
  | mp _ _ ih₁ ih₂ =>
    exact WSeqProvable.cut_zero_left _ ih₂
      (by simpa using WSeqProvable.cut_zero_left _ ih₁ (wSeq_imp_elim _ _))
  | axI1 A B =>
    obtain ⟨d⟩ := wSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (A := A) (by simp)
    exact ⟨.impR (.impR d)⟩
  | @axI2 A B C =>
    let Γ₀ : Multiset (Form Atm) := A ::ₘ (A.imp B) ::ₘ {A.imp (B.imp C)}
    obtain ⟨d⟩ := wSeq_mp
      (wSeq_mp (wSeq_id_mem (L := L) (Γ := Γ₀) (A := A.imp (B.imp C)) (by simp [Γ₀]))
        (wSeq_id_mem (A := A) (by simp [Γ₀])))
      (wSeq_mp (wSeq_id_mem (L := L) (Γ := Γ₀) (A := A.imp B) (by simp [Γ₀]))
        (wSeq_id_mem (A := A) (by simp [Γ₀])))
    exact ⟨.impR (.impR (.impR d))⟩
  | axC1 A B =>
    obtain ⟨d⟩ := wSeq_id_mem (L := L) (Γ := A ::ₘ B ::ₘ 0) (A := A) (by simp)
    exact ⟨.impR (.andL d)⟩
  | axC2 A B =>
    obtain ⟨d⟩ := wSeq_id_mem (L := L) (Γ := A ::ₘ B ::ₘ 0) (A := B) (by simp)
    exact ⟨.impR (.andL d)⟩
  | axC3 A B =>
    obtain ⟨dA⟩ := wSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (A := A) (by simp)
    obtain ⟨dB⟩ := wSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (A := B) (by simp)
    exact ⟨.impR (.impR (.andR dA dB))⟩
  | axD1 A B =>
    obtain ⟨d⟩ := WSeqDeriv.init_general A (L := L)
    exact ⟨.impR (.orR₁ d)⟩
  | axD2 A B =>
    obtain ⟨d⟩ := WSeqDeriv.init_general B (L := L)
    exact ⟨.impR (.orR₂ d)⟩
  | @axD3 A B C =>
    let Γ₁ : Multiset (Form Atm) := A ::ₘ (B.imp C) ::ₘ {A.imp C}
    let Γ₂ : Multiset (Form Atm) := B ::ₘ (B.imp C) ::ₘ {A.imp C}
    obtain ⟨d₁⟩ := wSeq_mp (wSeq_id_mem (L := L) (Γ := Γ₁) (A := A.imp C) (by simp [Γ₁]))
      (wSeq_id_mem (A := A) (by simp [Γ₁]))
    obtain ⟨d₂⟩ := wSeq_mp (wSeq_id_mem (L := L) (Γ := Γ₂) (A := B.imp C) (by simp [Γ₂]))
      (wSeq_id_mem (A := B) (by simp [Γ₂]))
    exact ⟨.impR (.impR (.impR (.orL d₁ d₂)))⟩
  | axEFQ A => exact ⟨.impR (.botL 0 (some A))⟩
  | axDualAnd A => exact wSeq_axDualAnd A
  | @monBox A B _ ih =>
    obtain ⟨d⟩ := WSeqProvable.cut_zero_left (A.imp B) ih (wSeq_imp_elim A B)
    cases hC : L.hasC
    · exact ⟨.impR (.mBox hC 0 d)⟩
    · cases hN : L.hasN
      · rw [← Multiset.cons_zero A] at d
        exact ⟨.impR (by simpa using WSeqDeriv.cBox hC hN 0 0 d)⟩
      · exact ⟨.impR (by simpa using WSeqDeriv.kBox hC hN {A} 0 d)⟩
  | @monDia A B _ ih =>
    obtain ⟨d⟩ := WSeqProvable.cut_zero_left (A.imp B) ih (wSeq_imp_elim A B)
    cases hC : L.hasC
    · exact ⟨.impR (.mDia hC 0 d)⟩
    · cases hN : L.hasN
      · rw [← Multiset.cons_zero A] at d
        exact ⟨.impR (by simpa using WSeqDeriv.cDia hC hN 0 0 d)⟩
      · rw [← Multiset.cons_zero A] at d
        exact ⟨.impR (by simpa using WSeqDeriv.kDia hC hN 0 0 d)⟩
  | axNBox hN => exact wSeq_axNBox hN
  | axCBox hC A B => exact wSeq_axCBox hC A B
  | axKDia hC A B => exact wSeq_axKDia hC A B
  | axPDia hP => exact wSeq_axPDia_of_hasEffectiveP (hasEffectiveP_of_hasDirectP hP)
  | axD hD A => exact wSeq_axD hD A
  | axTBox hT A => exact wSeq_axTBox hT A
  | axTDia hT A => exact wSeq_axTDia hT A

private lemma wSeq_conjList (l : List (Form Atm)) :
    WSeqProvable L (l : Multiset (Form Atm)) (some (conjList l)) := by
  induction l with
  | nil => exact ⟨.impR (.botL 0 (some .bot))⟩
  | cons A tl ih =>
    cases tl with
    | nil => exact WSeqDeriv.init_general A
    | cons B tl' =>
      rw [conjList_cons_cons, ← Multiset.cons_coe]
      obtain ⟨dA⟩ := wSeq_id_mem (L := L) (Γ := A ::ₘ ((B :: tl' : List (Form Atm)) :
        Multiset (Form Atm))) (A := A) (by simp)
      obtain ⟨dRest⟩ := WSeqProvable.wkL A ih
      exact ⟨.andR dA dRest⟩

private lemma wSeq_conjMultiset (Γ : Multiset (Form Atm)) :
    WSeqProvable L Γ (some (conjMultiset Γ)) := by
  have h := wSeq_conjList (L := L) Γ.toList
  rwa [Multiset.coe_toList, ← conjMultiset_def] at h

private lemma wSeq_optDisj_left (Δ : Option (Form Atm)) :
    WSeqProvable L {optDisj Δ} Δ := by
  cases Δ with
  | none => exact ⟨.botL 0 none⟩
  | some A => exact WSeqDeriv.init_general A

private lemma wSeqProvable_of_wl_conjMultiset_imp_optDisj {Γ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (h : WLProvable L ((conjMultiset Γ).imp (optDisj Δ))) :
    WSeqProvable L Γ Δ := by
  have h0 := wlProvable_to_wSeqProvable h
  have h1 := WSeqProvable.cut_zero_left _ h0 (wSeq_imp_elim (conjMultiset Γ) (optDisj Δ))
  have h2 := WSeqProvable.cut_singleton (optDisj Δ) h1 (wSeq_optDisj_left Δ)
  exact WSeqProvable.cut_singleton (conjMultiset Γ) (wSeq_conjMultiset Γ) h2

end HilbertToSequent

/-! ### Forward Direction: Sequent Derivability to Hilbert Provability -/

section SequentToHilbert

variable {Atm : Type u} {L : ModalSystem}

private lemma liftIPL₂ {P Q R : Form Atm} (h : IPLProves {P, Q} R)
    (hP : WLProvable L P) (hQ : WLProvable L Q) : WLProvable L R :=
  WLProvable.liftIPL h fun _ hm ↦ by
    rcases Set.mem_insert_iff.mp hm with rfl | hm'
    · exact hP
    · rw [Set.mem_singleton_iff.mp hm']; exact hQ

private lemma wl_conj_mem {Γ : Multiset (Form Atm)} {A : Form Atm} (h : A ∈ Γ) :
    WLProvable L ((conjMultiset Γ).imp A) :=
  WLProvable.of_ipl (IPLProves.conjMultiset_mem h)

private lemma wl_conj_add_left (Γ₁ Γ₂ : Multiset (Form Atm)) :
    WLProvable L ((conjMultiset (Γ₁ + Γ₂)).imp (conjMultiset Γ₁)) :=
  WLProvable.imp_trans (WLProvable.of_ipl (IPLProves.conjMultiset_add Γ₁ Γ₂).biimp_elim_left)
    (.axC1 _ _)

private lemma wl_conj_cons_imp (A : Form Atm) (Γ : Multiset (Form Atm)) :
    WLProvable L ((conjMultiset (A ::ₘ Γ)).imp (A.and (conjMultiset Γ))) :=
  WLProvable.of_ipl (IPLProves.conjMultiset_cons A Γ).biimp_elim_left

private lemma wl_imp_conj_cons (A : Form Atm) (Γ : Multiset (Form Atm)) :
    WLProvable L ((A.and (conjMultiset Γ)).imp (conjMultiset (A ::ₘ Γ))) :=
  WLProvable.of_ipl (IPLProves.conjMultiset_cons A Γ).biimp_elim_right

private lemma wl_conj_pair (A B : Form Atm) :
    WLProvable L ((A.and B).imp (conjMultiset {A, B})) := by
  rw [Multiset.insert_eq_cons]
  exact WLProvable.imp_trans
    (WLProvable.and_mono (WLProvable.imp_refl A)
      (by rw [conjMultiset_singleton]; exact WLProvable.imp_refl B))
    (wl_imp_conj_cons A {B})

private lemma wl_imp_optDisj_of_bot {X : Form Atm} (h : WLProvable L (X.imp .bot))
    (Δ : Option (Form Atm)) : WLProvable L (X.imp (optDisj Δ)) :=
  WLProvable.imp_trans h (.axEFQ (optDisj Δ))

private lemma wl_mem_neg_imp_optDisj {X : Form Atm} {Γ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hmem : X ∈ Γ) (h : WLProvable L X.neg) :
    WLProvable L ((conjMultiset Γ).imp (optDisj Δ)) :=
  wl_imp_optDisj_of_bot (WLProvable.imp_trans (wl_conj_mem hmem) h) Δ

private lemma wl_two_mem_neg_imp_optDisj {X Y : Form Atm} {Γ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (hX : X ∈ Γ) (hY : Y ∈ Γ) (h : WLProvable L (X.and Y).neg) :
    WLProvable L ((conjMultiset Γ).imp (optDisj Δ)) :=
  wl_imp_optDisj_of_bot
    (WLProvable.imp_trans (WLProvable.imp_and (wl_conj_mem hX) (wl_conj_mem hY)) h) Δ

private lemma wl_cons_imp_to_imp {A : Form Atm} {Γ : Multiset (Form Atm)} {B : Form Atm}
    (h : WLProvable L ((conjMultiset (A ::ₘ Γ)).imp B)) :
    WLProvable L ((conjMultiset Γ).imp (A.imp B)) :=
  WLProvable.and_imp (WLProvable.imp_trans (WLProvable.of_ipl (IPLProves.and_comm _ _))
    (WLProvable.imp_trans (wl_imp_conj_cons A Γ) h))

private lemma wl_mem_add_neg_imp_optDisj {X : Form Atm} {Λ Γ' : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} (h : WLProvable L ((conjMultiset Λ).imp X.neg)) :
    WLProvable L ((conjMultiset (X ::ₘ (Λ + Γ'))).imp (optDisj Δ)) :=
  wl_imp_optDisj_of_bot
    (WLProvable.imp_trans (wl_conj_cons_imp X (Λ + Γ'))
      (WLProvable.imp_trans
        (WLProvable.and_mono (WLProvable.imp_refl X)
          (WLProvable.imp_trans (wl_conj_add_left Λ Γ') h))
        (WLProvable.of_ipl (by
          rw [← IPLProves.deduction]
          have hP := IPLProves.hyp (Set.mem_insert (X.and X.neg) ∅)
          exact .mp (IPLProves.and_elim_right hP) (IPLProves.and_elim_left hP))))) Δ

private lemma wl_box_neg_imp_neg_dia (A : Form Atm) :
    WLProvable L ((Form.box A.neg).imp (Form.dia A).neg) := by
  have hBot : IPLProves ∅ (A.neg.and A).neg := by
    rw [Form.neg_def, ← IPLProves.deduction]
    have hP := IPLProves.hyp (Set.mem_insert (A.neg.and A) ∅)
    exact .mp (IPLProves.and_elim_left hP) (IPLProves.and_elim_right hP)
  exact .mp (WLProvable.of_ipl
    (IPLProves.neg_and_imp_imp_neg_left (Form.box A.neg) (Form.dia A)))
    (WLProvable.rdualAnd (WLProvable.of_ipl hBot))

private lemma wl_impL_step {A B : Form Atm} {Γ : Multiset (Form Atm)} {D : Form Atm}
    (h₁ : WLProvable L ((conjMultiset (A.imp B ::ₘ Γ)).imp A))
    (h₂ : WLProvable L ((conjMultiset (B ::ₘ Γ)).imp D)) :
    WLProvable L ((conjMultiset (A.imp B ::ₘ Γ)).imp D) := by
  have h₁' := WLProvable.imp_trans (wl_imp_conj_cons (A.imp B) Γ) h₁
  have h₂' := WLProvable.imp_trans (wl_imp_conj_cons B Γ) h₂
  refine WLProvable.imp_trans (wl_conj_cons_imp (A.imp B) Γ) (liftIPL₂ ?_ h₁' h₂')
  rw [← IPLProves.deduction]
  have hX : IPLProves (insert ((A.imp B).and (conjMultiset Γ))
      {((A.imp B).and (conjMultiset Γ)).imp A, (B.and (conjMultiset Γ)).imp D})
      ((A.imp B).and (conjMultiset Γ)) := .hyp (Set.mem_insert _ _)
  have hA : IPLProves _ A := .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hX
  have hBC : IPLProves _ (B.and (conjMultiset Γ)) :=
    IPLProves.and_intro (.mp (IPLProves.and_elim_left hX) hA) (IPLProves.and_elim_right hX)
  exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hBC

private lemma wl_andL_step {A B : Form Atm} {Γ : Multiset (Form Atm)} {D : Form Atm}
    (h : WLProvable L ((conjMultiset (A ::ₘ B ::ₘ Γ)).imp D)) :
    WLProvable L ((conjMultiset (A.and B ::ₘ Γ)).imp D) := by
  have hAssoc : WLProvable L
      (((A.and B).and (conjMultiset Γ)).imp (A.and (B.and (conjMultiset Γ)))) :=
    WLProvable.of_ipl (by
      rw [← IPLProves.deduction]
      have hX := IPLProves.hyp (Set.mem_insert ((A.and B).and (conjMultiset Γ)) ∅)
      exact IPLProves.and_intro (IPLProves.and_elim_left (IPLProves.and_elim_left hX))
        (IPLProves.and_intro (IPLProves.and_elim_right (IPLProves.and_elim_left hX))
          (IPLProves.and_elim_right hX)))
  refine WLProvable.imp_trans (wl_conj_cons_imp (A.and B) Γ) (WLProvable.imp_trans hAssoc ?_)
  exact WLProvable.imp_trans
    (WLProvable.and_mono (WLProvable.imp_refl A) (wl_imp_conj_cons B Γ))
    (WLProvable.imp_trans (wl_imp_conj_cons A (B ::ₘ Γ)) h)

private lemma ipl_orL_taut (A B C D : Form Atm) :
    IPLProves {(A.and C).imp D, (B.and C).imp D} (((A.or B).and C).imp D) := by
  rw [← IPLProves.deduction]
  let S : Set (Form Atm) :=
    insert ((A.or B).and C) {(A.and C).imp D, (B.and C).imp D}
  have hX : IPLProves S ((A.or B).and C) := .hyp (Set.mem_insert _ _)
  have hAC : IPLProves S (A.imp D) := by
    rw [← IPLProves.deduction]
    have hRule : IPLProves (insert A S) ((A.and C).imp D) :=
      .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hC : IPLProves (insert A S) C :=
      IPLProves.and_elim_right (IPLProves.mono (Set.subset_insert _ _) hX)
    exact .mp hRule (IPLProves.and_intro (.hyp (Set.mem_insert _ _)) hC)
  have hBC : IPLProves S (B.imp D) := by
    rw [← IPLProves.deduction]
    have hRule : IPLProves (insert B S) ((B.and C).imp D) :=
      .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hC : IPLProves (insert B S) C :=
      IPLProves.and_elim_right (IPLProves.mono (Set.subset_insert _ _) hX)
    exact .mp hRule (IPLProves.and_intro (.hyp (Set.mem_insert _ _)) hC)
  exact IPLProves.or_elim hAC hBC (IPLProves.and_elim_left hX)

private lemma wl_orL_step {A B : Form Atm} {Γ : Multiset (Form Atm)} {D : Form Atm}
    (h₁ : WLProvable L ((conjMultiset (A ::ₘ Γ)).imp D))
    (h₂ : WLProvable L ((conjMultiset (B ::ₘ Γ)).imp D)) :
    WLProvable L ((conjMultiset (A.or B ::ₘ Γ)).imp D) :=
  WLProvable.imp_trans (wl_conj_cons_imp (A.or B) Γ)
    (liftIPL₂ (ipl_orL_taut A B (conjMultiset Γ) D)
      (WLProvable.imp_trans (wl_imp_conj_cons A Γ) h₁)
      (WLProvable.imp_trans (wl_imp_conj_cons B Γ) h₂))

private lemma hasEffectiveP_of_hasRuleP {L : ModalSystem} (hp : L.hasRuleP = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd hp (by decide) | decide

private lemma hasEffectiveP_of_hasD {L : ModalSystem} (hd : L.hasD = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd hd (by decide) | decide

private lemma wl_kBox_rule (hc : L.hasC = true) (hn : L.hasN = true)
    (Γ Γ' : Multiset (Form Atm)) {A : Form Atm} (h : WLProvable L ((conjMultiset Γ).imp A)) :
    WLProvable L ((conjMultiset (boxMultiset Γ + Γ')).imp (.box A)) := by
  by_cases hΓ : Γ = 0
  · subst hΓ
    have hA : WLProvable L A := .mp (by simpa [conjMultiset_zero] using h) WLProvable.top
    exact .mp (.axI1 (.box A) _) (WLProvable.nec hn hA)
  · exact WLProvable.imp_trans (wl_conj_add_left (boxMultiset Γ) Γ')
      (WLProvable.imp_trans (WLProvable.cBox_multiset hc hΓ) (.monBox h))

private lemma wl_cDia_rule (hc : L.hasC = true) (Γ Γ' : Multiset (Form Atm)) {A B : Form Atm}
    (h : WLProvable L ((conjMultiset (A ::ₘ Γ)).imp B)) :
    WLProvable L ((conjMultiset (.dia A ::ₘ (boxMultiset Γ + Γ'))).imp (.dia B)) := by
  by_cases hΓ : Γ = 0
  · subst hΓ
    rw [Multiset.cons_zero, conjMultiset_singleton] at h
    exact WLProvable.imp_trans (wl_conj_mem (Multiset.mem_cons_self (Form.dia A) _)) (.monDia h)
  · have hBoxImp : WLProvable L ((conjMultiset (boxMultiset Γ)).imp (Form.box (A.imp B))) :=
      WLProvable.imp_trans (WLProvable.cBox_multiset hc hΓ) (.monBox (wl_cons_imp_to_imp h))
    have hDiaImp :
        WLProvable L ((conjMultiset (boxMultiset Γ)).imp ((Form.dia A).imp (Form.dia B))) :=
      WLProvable.imp_trans hBoxImp (.axKDia hc A B)
    have hAnd : WLProvable L
        (((Form.dia A).and (conjMultiset (boxMultiset Γ))).imp (Form.dia B)) :=
      WLProvable.imp_trans (WLProvable.of_ipl (IPLProves.and_comm _ _))
        (WLProvable.imp_trans (WLProvable.and_mono hDiaImp (WLProvable.imp_refl (Form.dia A)))
          (WLProvable.of_ipl (by
            rw [← IPLProves.deduction]
            have hX := IPLProves.hyp
              (Set.mem_insert (((Form.dia A).imp (Form.dia B)).and (Form.dia A)) ∅)
            exact .mp (IPLProves.and_elim_left hX) (IPLProves.and_elim_right hX))))
    exact WLProvable.imp_trans (wl_conj_cons_imp (Form.dia A) (boxMultiset Γ + Γ'))
      (WLProvable.imp_trans (WLProvable.and_mono (WLProvable.imp_refl (Form.dia A))
        (wl_conj_add_left (boxMultiset Γ) Γ')) hAnd)

private lemma wlProvable_of_wSeqDeriv {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)}
    (d : WSeqDeriv L Γ Δ) : WLProvable L ((conjMultiset Γ).imp (optDisj Δ)) := by
  induction d with
  | init Γ p => exact wl_conj_mem (Multiset.mem_cons_self (.var p) Γ)
  | botL Γ Δ => exact wl_imp_optDisj_of_bot (wl_conj_mem (Multiset.mem_cons_self .bot Γ)) Δ
  | impL _ _ ih₁ ih₂ => exact wl_impL_step ih₁ ih₂
  | impR _ ih => exact wl_cons_imp_to_imp ih
  | andR _ _ ih₁ ih₂ => exact WLProvable.imp_and ih₁ ih₂
  | andL _ ih => exact wl_andL_step ih
  | orR₁ _ ih => exact WLProvable.imp_trans ih (.axD1 _ _)
  | orR₂ _ ih => exact WLProvable.imp_trans ih (.axD2 _ _)
  | orL _ _ ih₁ ih₂ => exact wl_orL_step ih₁ ih₂
  | mBox _ Γ' _ ih =>
    rw [conjMultiset_singleton, optDisj_some] at ih
    exact WLProvable.imp_trans (wl_conj_mem (Multiset.mem_cons_self _ Γ')) (.monBox ih)
  | mDia _ Γ' _ ih =>
    rw [conjMultiset_singleton, optDisj_some] at ih
    exact WLProvable.imp_trans (wl_conj_mem (Multiset.mem_cons_self _ Γ')) (.monDia ih)
  | @dualAndM _ Γ' Δ A B _ ih =>
    have hNeg : WLProvable L (A.and B).neg :=
      WLProvable.imp_trans (wl_conj_pair A B) (by simpa [optDisj_none] using ih)
    exact wl_two_mem_neg_imp_optDisj (by simp) (by simp) (WLProvable.rdualAnd hNeg)
  | @cBox hc _ Γ Γ' A B _ ih =>
    have hBox :
        WLProvable L ((conjMultiset (Form.box A ::ₘ boxMultiset Γ)).imp (Form.box B)) := by
      rw [← boxMultiset_cons]
      exact WLProvable.imp_trans (WLProvable.cBox_multiset hc Multiset.cons_ne_zero)
        (.monBox ih)
    rw [← Multiset.cons_add]
    exact WLProvable.imp_trans (wl_conj_add_left (Form.box A ::ₘ boxMultiset Γ) Γ') hBox
  | cDia hc _ Γ Γ' _ ih => exact wl_cDia_rule hc Γ Γ' ih
  | @dualAndC hc _ Γ Γ' Δ A B _ ih =>
    have hih : WLProvable L ((conjMultiset (B ::ₘ (A ::ₘ Γ))).imp .bot) := by
      rw [Multiset.cons_swap]; exact ih
    have hNegB : WLProvable L ((conjMultiset (A ::ₘ Γ)).imp B.neg) := wl_cons_imp_to_imp hih
    have hNegDiaB :
        WLProvable L ((conjMultiset (Form.box A ::ₘ boxMultiset Γ)).imp (Form.dia B).neg) := by
      rw [← boxMultiset_cons]
      exact WLProvable.imp_trans (WLProvable.cBox_multiset hc Multiset.cons_ne_zero)
        (WLProvable.imp_trans (.monBox hNegB) (wl_box_neg_imp_neg_dia B))
    rw [Multiset.cons_swap (Form.box A) (Form.dia B), ← Multiset.cons_add (Form.box A)]
    exact wl_mem_add_neg_imp_optDisj hNegDiaB
  | kBox hc hn Γ Γ' _ ih => exact wl_kBox_rule hc hn Γ Γ' ih
  | kDia hc _ Γ Γ' _ ih => exact wl_cDia_rule hc Γ Γ' ih
  | @dualAndK hc hn Γ Γ' Δ A _ ih =>
    by_cases hΓ : Γ = 0
    · subst hΓ
      rw [Multiset.cons_zero, conjMultiset_singleton, optDisj_none] at ih
      exact wl_mem_neg_imp_optDisj (Multiset.mem_cons_self (Form.dia A) _)
        (WLProvable.imp_trans (.monDia ih) (WLProvable.axNDia hn))
    · have hNegA : WLProvable L ((conjMultiset Γ).imp A.neg) := wl_cons_imp_to_imp ih
      have hNegDiaA : WLProvable L ((conjMultiset (boxMultiset Γ)).imp (Form.dia A).neg) :=
        WLProvable.imp_trans (WLProvable.cBox_multiset hc hΓ)
          (WLProvable.imp_trans (.monBox hNegA) (wl_box_neg_imp_neg_dia A))
      exact wl_mem_add_neg_imp_optDisj hNegDiaA
  | nBox _ hn Γ' _ ih =>
    have hA : WLProvable L _ := .mp (by simpa [conjMultiset_zero] using ih) WLProvable.top
    exact .mp (.axI1 (.box _) _) (WLProvable.nec hn hA)
  | nDia _ hn Γ' Δ _ ih =>
    rw [conjMultiset_singleton, optDisj_none] at ih
    exact wl_mem_neg_imp_optDisj (Multiset.mem_cons_self (.dia _) Γ')
      (WLProvable.imp_trans (.monDia ih) (WLProvable.axNDia hn))
  | pBox hp Γ' Δ _ ih =>
    rw [conjMultiset_singleton, optDisj_none] at ih
    exact wl_mem_neg_imp_optDisj (Multiset.mem_cons_self (.box _) Γ')
      (WLProvable.imp_trans (.monBox ih) (WLProvable.axPBox (hasEffectiveP_of_hasRuleP hp)))
  | pDia hp Γ' _ ih =>
    rw [conjMultiset_zero, optDisj_some] at ih
    exact .mp (.axI1 (.dia _) _)
      (.mp (.monDia ih) (WLProvable.axPDia_of_hasEffectiveP (hasEffectiveP_of_hasRuleP hp)))
  | dRule _ hd Γ' _ ih =>
    rw [conjMultiset_singleton, optDisj_some] at ih
    exact WLProvable.imp_trans (wl_conj_mem (Multiset.mem_cons_self (.box _) Γ'))
      (WLProvable.imp_trans (.monBox ih) (.axD hd _))
  | @dBox _ hd Γ' Δ A B _ ih =>
    have hNeg : WLProvable L (A.and B).neg :=
      WLProvable.imp_trans (wl_conj_pair A B) (by simpa [optDisj_none] using ih)
    have hNegBox : WLProvable L ((Form.box A).and (Form.box B)).neg :=
      WLProvable.imp_trans (WLProvable.and_mono (WLProvable.imp_refl (Form.box A)) (.axD hd B))
        (WLProvable.rdualAnd hNeg)
    exact wl_two_mem_neg_imp_optDisj (by simp) (by simp) hNegBox
  | cdRule hc hd Γ Γ' _ ih =>
    by_cases hΓ : Γ = 0
    · subst hΓ
      rw [conjMultiset_zero, optDisj_some] at ih
      exact .mp (.axI1 (.dia _) _)
        (.mp (.monDia ih) (WLProvable.axPDia_of_hasEffectiveP (hasEffectiveP_of_hasD hd)))
    · exact WLProvable.imp_trans (wl_conj_add_left (boxMultiset Γ) Γ')
        (WLProvable.imp_trans (WLProvable.cBox_multiset hc hΓ)
          (WLProvable.imp_trans (.monBox ih) (.axD hd _)))
  | cdBox hc hd Γ Γ' Δ _ ih =>
    classical
    by_cases hΓ : Γ = 0
    · subst hΓ
      have hBot : WLProvable L .bot := .mp (by simpa [conjMultiset_zero] using ih) WLProvable.top
      exact .mp (.axI1 (optDisj Δ) _) (.mp (.axEFQ (optDisj Δ)) hBot)
    · obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hΓ
      have hEq : B ::ₘ Γ.erase B = Γ := Multiset.cons_erase hB
      by_cases hΓ' : Γ.erase B = 0
      · have hGB : Γ = {B} := by rw [← hEq, hΓ', Multiset.cons_zero]
        subst hGB
        rw [conjMultiset_singleton, optDisj_none] at ih
        exact wl_mem_neg_imp_optDisj
          (Multiset.mem_add.mpr (Or.inl (mem_boxMultiset.mpr ⟨B, by simp, rfl⟩)))
          (WLProvable.imp_trans (.monBox ih) (WLProvable.axPBox (hasEffectiveP_of_hasD hd)))
      · have hih : WLProvable L ((conjMultiset (B ::ₘ Γ.erase B)).imp .bot) := by rwa [hEq]
        have hDiaNegB :
            WLProvable L ((conjMultiset (boxMultiset (Γ.erase B))).imp (Form.dia B.neg)) :=
          WLProvable.imp_trans (WLProvable.cBox_multiset hc hΓ')
            (WLProvable.imp_trans (.axD hd _) (.monDia (wl_cons_imp_to_imp hih)))
        have hBoxImpNeg : WLProvable L ((Form.dia B.neg).imp (Form.box B).neg) :=
          .mp (WLProvable.of_ipl (IPLProves.neg_and_imp_imp_neg (Form.box B) (Form.dia B.neg)))
            (.axDualAnd B)
        have hboxEq : boxMultiset Γ = Form.box B ::ₘ boxMultiset (Γ.erase B) := by
          conv_lhs => rw [← hEq, boxMultiset_cons]
        rw [hboxEq, Multiset.cons_add]
        exact wl_mem_add_neg_imp_optDisj (WLProvable.imp_trans hDiaNegB hBoxImpNeg)
  | @tBox ht Γ Δ A _ ih =>
    have hStep : WLProvable L (((Form.box A).and (conjMultiset Γ)).imp
        ((Form.box A).and (A.and (conjMultiset Γ)))) :=
      WLProvable.imp_and (.axC1 _ _)
        (WLProvable.imp_and (WLProvable.imp_trans (.axC1 _ _) (.axTBox ht A)) (.axC2 _ _))
    exact WLProvable.imp_trans (wl_conj_cons_imp (Form.box A) Γ)
      (WLProvable.imp_trans hStep
        (WLProvable.imp_trans (WLProvable.and_mono (WLProvable.imp_refl (Form.box A))
          (wl_imp_conj_cons A Γ))
          (WLProvable.imp_trans (wl_imp_conj_cons (Form.box A) (A ::ₘ Γ)) ih)))
  | tDia ht Γ _ ih => exact WLProvable.imp_trans ih (.axTDia ht _)

end SequentToHilbert

/-! ### Main Equivalence Theorems (`th:eq seq ax`) -/

section MainEquivalence

variable {Atm : Type u} {L : ModalSystem}

/-- Equivalence between single-succedent sequent provability `G_{WL} ⊢ Γ ⇒ Δ` and Hilbert
provability `⊢_{WL} ⋀Γ → ⋁Δ` (`th:eq seq ax`, Sec. 3.1). -/
theorem wSeqProvable_iff_conjMultiset_imp_optDisj {Γ : Multiset (Form Atm)}
    {Δ : Option (Form Atm)} :
    WSeqProvable L Γ Δ ↔ WLProvable L ((conjMultiset Γ).imp (optDisj Δ)) :=
  ⟨fun ⟨d⟩ ↦ wlProvable_of_wSeqDeriv d, wSeqProvable_of_wl_conjMultiset_imp_optDisj⟩

/-- Equivalence between single-succedent sequent provability `G_{WL} ⊢ Γ ⇒ Δ` and Hilbert
provability of the sequent formula `seqFormula Γ Δ` (`th:eq seq ax`, Sec. 3.1). -/
theorem wSeqProvable_iff_wlProvable {Γ : Multiset (Form Atm)} {Δ : Option (Form Atm)} :
    WSeqProvable L Γ Δ ↔ WLProvable L (seqFormula Γ Δ) := by
  have hBi : WLProvable L ((seqFormula Γ Δ).biimp ((conjMultiset Γ).imp (optDisj Δ))) :=
    WLProvable.of_ipl (IPLProves.seqFormula_biimp_conjMultiset_imp Γ Δ)
  refine wSeqProvable_iff_conjMultiset_imp_optDisj.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact .mp (.mp (.axC2 _ _) hBi) h
  · exact .mp (.mp (.axC1 _ _) hBi) h

/-- Specialization of `th:eq seq ax` to empty antecedents `G_{WL} ⊢ 0 ⇒ A ↔ ⊢_{WL} A`. -/
theorem wSeqProvable_nil_some_iff {A : Form Atm} :
    WSeqProvable L 0 (some A) ↔ WLProvable L A := by
  rw [wSeqProvable_iff_wlProvable, seqFormula_zero, optDisj_some]

/-- Specialization of `th:eq seq ax` to singleton antecedents
`G_{WL} ⊢ {A} ⇒ B ↔ ⊢_{WL} A → B`. -/
theorem wSeqProvable_singleton_some_iff {A B : Form Atm} :
    WSeqProvable L {A} (some B) ↔ WLProvable L (A.imp B) := by
  rw [wSeqProvable_iff_wlProvable, seqFormula_singleton, optDisj_some]

end MainEquivalence

end Papers.arxiv_2210_09937
