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
public import Papers.arxiv_2210_09937.ClassicalHilbert
public import Papers.arxiv_2210_09937.ClassicalSequent

import Papers.arxiv_2210_09937.Propositional
import Papers.arxiv_2210_09937.ClassicalSequentContraction
import Papers.arxiv_2210_09937.ClassicalSequentCut
import Mathlib.Data.Multiset.ZeroCons

/-!
# Equivalence Between Classical Sequent Calculi and Hilbert Systems

Equivalence between the multi-succedent G3-style sequent calculi `CSeqProvable` (`G_L`) and the
classical modal Hilbert systems `ClassicalProvable` (`L`) for all fourteen classical modal logics
(`arXiv:2210.09937`, Sec. 2).

## Main declarations

- `Papers.arxiv_2210_09937.cSeqProvable_iff_conjMultiset_imp_disjMultiset`:
  `CSeqProvable L Γ Δ ↔ ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset Δ))`.
- `Papers.arxiv_2210_09937.cSeqProvable_iff_classicalProvable`:
  `CSeqProvable L Γ Δ ↔ ClassicalProvable L (cSeqFormula Γ Δ)`.
- `Papers.arxiv_2210_09937.cSeqProvable_nil_singleton_iff`:
  `CSeqProvable L 0 {A} ↔ ClassicalProvable L A`.
- `Papers.arxiv_2210_09937.cSeqProvable_singleton_singleton_iff`:
  `CSeqProvable L {A} {B} ↔ ClassicalProvable L (A.imp B)`.

## Source correspondence

- Equivalence between `G_L` and `L` for all 14 classical modal logics (Sec. 2):
  `cSeqProvable_iff_conjMultiset_imp_disjMultiset`, `cSeqProvable_iff_classicalProvable`,
  `cSeqProvable_nil_singleton_iff`, `cSeqProvable_singleton_singleton_iff`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

private local instance instMultisetAddAssoc {α : Type u} :
    Std.Associative (α := Multiset α) (· + ·) :=
  ⟨Multiset.add_assoc⟩

private local instance instMultisetAddComm {α : Type u} :
    Std.Commutative (α := Multiset α) (· + ·) :=
  ⟨Multiset.add_comm⟩

/-! ### Backward Direction: Hilbert Provability to Sequent Provability -/

section HilbertToSequent

variable {Atm : Type u} {L : ModalSystem}

private lemma cSeq_mk {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Form Atm)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (h : CSeqProvable L Γ₂ Δ₂) :
    CSeqProvable L Γ₁ Δ₁ := by
  subst hΓ; subst hΔ; exact h

private lemma cSeq_wkL {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h : CSeqProvable L Γ Δ) : CSeqProvable L (A ::ₘ Γ) Δ :=
  let ⟨d⟩ := h; ⟨(CSeqDeriv.hp_Lwk A d).1⟩

private lemma cSeq_wkR {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h : CSeqProvable L Γ Δ) : CSeqProvable L Γ (A ::ₘ Δ) :=
  let ⟨d⟩ := h; ⟨(CSeqDeriv.hp_Rwk A d).1⟩

private lemma cSeq_wkL_add (Γ₁ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L Γ Δ) : CSeqProvable L (Γ₁ + Γ) Δ := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Lwk_add Γ₁ ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma cSeq_wkR_add (Δ₁ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L Γ Δ) : CSeqProvable L Γ (Δ₁ + Δ) := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Rwk_add Δ₁ ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma cSeq_ctrL {Γ Δ : Multiset (Form Atm)} {A : Form Atm}
    (h : CSeqProvable L (A ::ₘ A ::ₘ Γ) Δ) : CSeqProvable L (A ::ₘ Γ) Δ := by
  obtain ⟨d⟩ := h
  obtain ⟨d', _⟩ := CSeqDeriv.hp_Lctr ⟨d, le_rfl⟩
  exact ⟨d'⟩

private lemma cSeq_ctrL_add (Γ₀ : Multiset (Form Atm)) {Γ Δ : Multiset (Form Atm)}
    (h : CSeqProvable L (Γ₀ + Γ₀ + Γ) Δ) : CSeqProvable L (Γ₀ + Γ) Δ := by
  induction Γ₀ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons a s ih =>
    have h1 : CSeqProvable L (a ::ₘ a ::ₘ (s + s + Γ)) Δ :=
      cSeq_mk (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl h
    have h2 : CSeqProvable L (s + s + (a ::ₘ Γ)) Δ :=
      cSeq_mk (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (cSeq_ctrL h1)
    exact cSeq_mk (by (repeat rw [← Multiset.singleton_add]); ac_rfl) rfl (ih h2)

private lemma pair_swap (X Y : Form Atm) : X ::ₘ ({Y} : Multiset (Form Atm)) = Y ::ₘ {X} := by
  rw [← Multiset.cons_zero, Multiset.cons_swap, Multiset.cons_zero]

private lemma cSeq_id_mem {Γ Δ : Multiset (Form Atm)} {A : Form Atm}
    (hΓ : A ∈ Γ) (hΔ : A ∈ Δ) : CSeqProvable L Γ Δ := by
  classical
  have h1 :=
    cSeq_wkL_add (Γ.erase A) (cSeq_wkR_add (Δ.erase A) (CSeqDeriv.init_general (L := L) A))
  exact cSeq_mk (by rw [Multiset.add_comm, Multiset.singleton_add, Multiset.cons_erase hΓ])
    (by rw [Multiset.add_comm, Multiset.singleton_add, Multiset.cons_erase hΔ]) h1

private lemma cSeq_imp_elim (A B : Form Atm) : CSeqProvable L (A.imp B ::ₘ {A}) {B} := by
  obtain ⟨d₁⟩ := cSeq_id_mem (L := L) (Γ := {A}) (Δ := A ::ₘ {B}) (A := A) (by simp) (by simp)
  obtain ⟨d₂⟩ := cSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (Δ := {B}) (A := B) (by simp) (by simp)
  exact ⟨.impL d₁ d₂⟩

private lemma cSeq_mp {Γ : Multiset (Form Atm)} {A B : Form Atm}
    (h₁ : CSeqProvable L Γ {A.imp B}) (h₂ : CSeqProvable L Γ {A}) :
    CSeqProvable L Γ {B} := by
  have h₁' : CSeqProvable L (A ::ₘ Γ) {B} := by
    have hc := CSeqProvable.cut (A.imp B) h₁ (cSeq_imp_elim A B)
    exact cSeq_mk (by rw [← Multiset.singleton_add, Multiset.add_comm])
      (by rw [Multiset.zero_add]) hc
  have h₂' : CSeqProvable L (Γ + Γ + 0) {B} := by
    have hc := CSeqProvable.cut A h₂ h₁'
    exact cSeq_mk (by rw [Multiset.add_zero]) (by rw [Multiset.zero_add]) hc
  simpa using cSeq_ctrL_add Γ h₂'

private lemma cSeq_cut_singleton {Γ Δ : Multiset (Form Atm)} (A : Form Atm)
    (h₁ : CSeqProvable L Γ {A}) (h₂ : CSeqProvable L {A} Δ) :
    CSeqProvable L Γ Δ :=
  cSeq_mk (by rw [Multiset.add_zero]) (by rw [Multiset.zero_add]) (CSeqProvable.cut A h₁ h₂)

private lemma cSeq_em_pair (A : Form Atm) : CSeqProvable L 0 {A, A.neg} := by
  obtain ⟨d₀⟩ := cSeq_id_mem (L := L) (Γ := {A}) (Δ := .bot ::ₘ {A}) (A := A) (by simp) (by simp)
  have d₁ : CSeqDeriv L 0 (A.neg ::ₘ {A}) := .impR d₀
  exact cSeq_mk rfl (by rw [Multiset.insert_eq_cons, pair_swap]) ⟨d₁⟩

private lemma cSeq_neg_pair (A : Form Atm) : CSeqProvable L {A, A.neg} 0 := by
  obtain ⟨dA⟩ := CSeqDeriv.init_general (L := L) A
  have d₁ : CSeqDeriv L (A.neg ::ₘ {A}) 0 := .impL dA (.botL {A} 0)
  exact cSeq_mk (by rw [Multiset.insert_eq_cons, pair_swap]) rfl ⟨d₁⟩

private lemma cSeq_axDual (A : Form Atm) :
    CSeqProvable L 0 {(Form.box A).biimp (Form.dia A.neg).neg} := by
  obtain ⟨dNeg⟩ := cSeq_neg_pair (L := L) A
  have hLeft0 : CSeqProvable L (.box A ::ₘ {.dia A.neg}) 0 := by
    cases hC : L.hasC
    · exact ⟨.dualAndM hC 0 0 dNeg⟩
    · cases hN : L.hasN
      · rw [Multiset.insert_eq_cons] at dNeg
        exact ⟨.dualAndC hC hN 0 0 0 dNeg⟩
      · have dNeg' : CSeqDeriv L (A.neg ::ₘ {A}) 0 := by
          rw [Multiset.pair_comm, Multiset.insert_eq_cons] at dNeg; exact dNeg
        exact cSeq_mk (by simp [pair_swap]) rfl ⟨.kDia hC hN {A} 0 0 0 dNeg'⟩
  obtain ⟨dL⟩ := cSeq_wkR .bot hLeft0
  have dL' : CSeqDeriv L (.dia A.neg ::ₘ .box A ::ₘ 0) (.bot ::ₘ 0) := by
    rw [← Multiset.cons_zero, Multiset.cons_swap] at dL; exact dL
  have dFwd : CSeqDeriv L 0 {(Form.box A).imp (Form.dia A.neg).neg} := .impR (.impR dL')
  obtain ⟨dOr⟩ := cSeq_em_pair (L := L) A
  have hRight0 : CSeqProvable L 0 (.box A ::ₘ {.dia A.neg}) := by
    cases hC : L.hasC
    · exact ⟨.dualOrM hC 0 0 dOr⟩
    · cases hN : L.hasN
      · rw [Multiset.insert_eq_cons] at dOr
        exact ⟨.dualOrC hC hN 0 0 0 dOr⟩
      · rw [Multiset.insert_eq_cons] at dOr
        exact cSeq_mk rfl (by simp) ⟨.kBox hC hN 0 0 {A.neg} 0 dOr⟩
  obtain ⟨dR⟩ := hRight0
  have dR' : CSeqDeriv L 0 (.dia A.neg ::ₘ {.box A}) := by
    rw [← Multiset.cons_zero, Multiset.cons_swap, Multiset.cons_zero]; exact dR
  have dBwd : CSeqDeriv L 0 {(Form.dia A.neg).neg.imp (Form.box A)} :=
    .impR (.impL dR' (.botL 0 {.box A}))
  rw [Form.biimp_def]
  exact ⟨.andR dFwd dBwd⟩

private lemma hasRuleP_of_hasAxiomP {L : ModalSystem} (h : L.hasAxiomP = true) :
    L.hasRuleP = true := by
  cases L <;> first | exact absurd h (by decide) | decide

private lemma classicalProvable_to_cSeqProvable {A : Form Atm} (h : ClassicalProvable L A) :
    CSeqProvable L 0 {A} := by
  induction h with
  | axI1 A B =>
    obtain ⟨d⟩ := cSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (Δ := {A}) (A := A) (by simp) (by simp)
    exact ⟨.impR (.impR d)⟩
  | @axI2 A B C =>
    let Γ₀ : Multiset (Form Atm) := A ::ₘ (A.imp B) ::ₘ {A.imp (B.imp C)}
    obtain ⟨d⟩ := cSeq_mp
      (cSeq_mp (cSeq_id_mem (L := L) (Γ := Γ₀) (Δ := {A.imp (B.imp C)}) (A := A.imp (B.imp C))
          (by simp [Γ₀]) (by simp))
        (cSeq_id_mem (Δ := {A}) (A := A) (by simp [Γ₀]) (by simp)))
      (cSeq_mp (cSeq_id_mem (L := L) (Γ := Γ₀) (Δ := {A.imp B}) (A := A.imp B) (by simp [Γ₀])
          (by simp))
        (cSeq_id_mem (Δ := {A}) (A := A) (by simp [Γ₀]) (by simp)))
    exact ⟨.impR (.impR (.impR d))⟩
  | axC1 A B =>
    obtain ⟨d⟩ := cSeq_id_mem (L := L) (Γ := A ::ₘ B ::ₘ 0) (Δ := {A}) (A := A) (by simp) (by simp)
    exact ⟨.impR (.andL d)⟩
  | axC2 A B =>
    obtain ⟨d⟩ := cSeq_id_mem (L := L) (Γ := A ::ₘ B ::ₘ 0) (Δ := {B}) (A := B) (by simp) (by simp)
    exact ⟨.impR (.andL d)⟩
  | axC3 A B =>
    obtain ⟨dA⟩ := cSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (Δ := {A}) (A := A) (by simp) (by simp)
    obtain ⟨dB⟩ := cSeq_id_mem (L := L) (Γ := B ::ₘ {A}) (Δ := {B}) (A := B) (by simp) (by simp)
    exact ⟨.impR (.impR (.andR dA dB))⟩
  | axD1 A B =>
    obtain ⟨d⟩ := cSeq_id_mem (L := L) (Γ := {A}) (Δ := A ::ₘ {B}) (A := A) (by simp) (by simp)
    exact ⟨.impR (.orR d)⟩
  | axD2 A B =>
    obtain ⟨d⟩ := cSeq_id_mem (L := L) (Γ := {B}) (Δ := A ::ₘ {B}) (A := B) (by simp) (by simp)
    exact ⟨.impR (.orR d)⟩
  | @axD3 A B C =>
    let Γ₁ : Multiset (Form Atm) := A ::ₘ (B.imp C) ::ₘ {A.imp C}
    let Γ₂ : Multiset (Form Atm) := B ::ₘ (B.imp C) ::ₘ {A.imp C}
    obtain ⟨d₁⟩ := cSeq_mp
      (cSeq_id_mem (L := L) (Γ := Γ₁) (Δ := {A.imp C}) (A := A.imp C) (by simp [Γ₁]) (by simp))
      (cSeq_id_mem (Δ := {A}) (A := A) (by simp [Γ₁]) (by simp))
    obtain ⟨d₂⟩ := cSeq_mp
      (cSeq_id_mem (L := L) (Γ := Γ₂) (Δ := {B.imp C}) (A := B.imp C) (by simp [Γ₂]) (by simp))
      (cSeq_id_mem (Δ := {B}) (A := B) (by simp [Γ₂]) (by simp))
    exact ⟨.impR (.impR (.impR (.orL d₁ d₂)))⟩
  | axEFQ A => exact ⟨.impR (.botL 0 {A})⟩
  | axEM A =>
    obtain ⟨d⟩ := cSeq_em_pair (L := L) A
    rw [Multiset.insert_eq_cons] at d
    exact ⟨.orR d⟩
  | mp _ _ ih₁ ih₂ => exact cSeq_mp ih₁ ih₂
  | axDual A => exact cSeq_axDual A
  | @monBox A B _ ih =>
    have hAB : CSeqProvable L {A} {B} :=
      cSeq_mk (by simp) (by simp) (CSeqProvable.cut (A.imp B) ih (cSeq_imp_elim A B))
    obtain ⟨d⟩ := hAB
    cases hC : L.hasC
    · exact ⟨.impR (.mBox hC 0 0 d)⟩
    · cases hN : L.hasN
      · exact ⟨.impR (by simpa using CSeqDeriv.cBox hC hN 0 0 0 0 d)⟩
      · exact ⟨.impR (by simpa using CSeqDeriv.kBox hC hN {A} 0 0 0 d)⟩
  | @monDia A B _ ih =>
    have hAB : CSeqProvable L {A} {B} :=
      cSeq_mk (by simp) (by simp) (CSeqProvable.cut (A.imp B) ih (cSeq_imp_elim A B))
    obtain ⟨d⟩ := hAB
    cases hC : L.hasC
    · exact ⟨.impR (.mDia hC 0 0 d)⟩
    · cases hN : L.hasN
      · exact ⟨.impR (by simpa using CSeqDeriv.cDia hC hN 0 0 0 0 d)⟩
      · exact ⟨.impR (by simpa using CSeqDeriv.kDia hC hN 0 0 {B} 0 d)⟩
  | axNBox hN =>
    have dTop : CSeqDeriv L 0 {(Form.top : Form Atm)} := .impR (.botL 0 {.bot})
    cases hC : L.hasC
    · exact ⟨.nBox hC hN 0 0 dTop⟩
    · exact ⟨by simpa using CSeqDeriv.kBox hC hN 0 0 0 0 dTop⟩
  | axCBox hC A B =>
    obtain ⟨dA⟩ := cSeq_id_mem (L := L) (Γ := A ::ₘ {B}) (Δ := {A}) (A := A) (by simp) (by simp)
    obtain ⟨dB⟩ := cSeq_id_mem (L := L) (Γ := A ::ₘ {B}) (Δ := {B}) (A := B) (by simp) (by simp)
    have dAB : CSeqDeriv L (A ::ₘ {B}) {A.and B} := .andR dA dB
    cases hN : L.hasN
    · have dBox : CSeqDeriv L (.box A ::ₘ {.box B}) {.box (A.and B)} := by
        simpa using CSeqDeriv.cBox hC hN {B} 0 0 0 dAB
      exact ⟨.impR (.andL dBox)⟩
    · have dBox : CSeqDeriv L (.box A ::ₘ {.box B}) {.box (A.and B)} := by
        simpa using CSeqDeriv.kBox hC hN (A ::ₘ {B}) 0 0 0 dAB
      exact ⟨.impR (.andL dBox)⟩
  | axPBox hP =>
    exact ⟨.impR (.pBox (hasRuleP_of_hasAxiomP hP) 0 {.bot} (.botL 0 0))⟩
  | axD hD A =>
    obtain ⟨dA⟩ := CSeqDeriv.init_general (L := L) A
    cases hC : L.hasC
    · exact ⟨.impR (.dRule hC hD 0 0 dA)⟩
    · exact ⟨.impR (by simpa using CSeqDeriv.cdRule hC hD {A} 0 {A} 0 dA)⟩
  | axTBox hT A =>
    obtain ⟨dA⟩ :=
      cSeq_id_mem (L := L) (Γ := .box A ::ₘ {A}) (Δ := {A}) (A := A) (by simp) (by simp)
    exact ⟨.impR (.tBox hT 0 {A} dA)⟩

private lemma cSeq_conjList (l : List (Form Atm)) :
    CSeqProvable L (l : Multiset (Form Atm)) {conjList l} := by
  induction l with
  | nil => exact ⟨.impR (.botL 0 {.bot})⟩
  | cons A tl ih =>
    cases tl with
    | nil => exact CSeqDeriv.init_general A
    | cons B tl' =>
      rw [conjList_cons_cons, ← Multiset.cons_coe]
      obtain ⟨dA⟩ := cSeq_id_mem (L := L)
        (Γ := A ::ₘ ((B :: tl' : List (Form Atm)) : Multiset (Form Atm)))
        (Δ := {A}) (A := A) (by simp) (by simp)
      obtain ⟨dRest⟩ := cSeq_wkL A ih
      exact ⟨.andR dA dRest⟩

private lemma cSeq_conjMultiset (Γ : Multiset (Form Atm)) :
    CSeqProvable L Γ {conjMultiset Γ} := by
  have h := cSeq_conjList (L := L) Γ.toList
  rwa [Multiset.coe_toList, ← conjMultiset_def] at h

private lemma cSeq_disjList (l : List (Form Atm)) :
    CSeqProvable L {disjList l} (l : Multiset (Form Atm)) := by
  induction l with
  | nil => exact ⟨.botL 0 0⟩
  | cons A tl ih =>
    cases tl with
    | nil => exact CSeqDeriv.init_general A
    | cons B tl' =>
      rw [disjList_cons_cons, ← Multiset.cons_coe]
      obtain ⟨dA⟩ := cSeq_id_mem (L := L) (Γ := {A})
        (Δ := A ::ₘ ((B :: tl' : List (Form Atm)) : Multiset (Form Atm)))
        (A := A) (by simp) (by simp)
      obtain ⟨dRest⟩ := cSeq_wkR A ih
      exact ⟨.orL dA dRest⟩

private lemma cSeq_disjMultiset (Δ : Multiset (Form Atm)) :
    CSeqProvable L {disjMultiset Δ} Δ := by
  have h := cSeq_disjList (L := L) Δ.toList
  rwa [Multiset.coe_toList, ← disjMultiset_def] at h

private lemma cSeqProvable_of_classical_conjMultiset_imp_disjMultiset
    {Γ Δ : Multiset (Form Atm)}
    (h : ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset Δ))) :
    CSeqProvable L Γ Δ := by
  have h0 := classicalProvable_to_cSeqProvable h
  have h1 : CSeqProvable L {conjMultiset Γ} {disjMultiset Δ} :=
    cSeq_mk (by simp) (by simp)
      (CSeqProvable.cut _ h0 (cSeq_imp_elim (conjMultiset Γ) (disjMultiset Δ)))
  have h2 := cSeq_cut_singleton (conjMultiset Γ) (cSeq_conjMultiset Γ) h1
  exact cSeq_cut_singleton (disjMultiset Δ) h2 (cSeq_disjMultiset Δ)

end HilbertToSequent

/-! ### Forward Direction: Sequent Derivability to Hilbert Provability -/

section SequentToHilbert

variable {Atm : Type u} {L : ModalSystem}

private lemma cl_imp_refl (A : Form Atm) : ClassicalProvable L (A.imp A) :=
  ClassicalProvable.of_ipl (IPLProves.imp_refl A)

private lemma cl_imp_trans {A B C : Form Atm} (h₁ : ClassicalProvable L (A.imp B))
    (h₂ : ClassicalProvable L (B.imp C)) : ClassicalProvable L (A.imp C) :=
  .mp (.mp (.axI2 A B C) (.mp (.axI1 (B.imp C) A) h₂)) h₁

private lemma liftIPL₁ {P R : Form Atm} (h : IPLProves {P} R)
    (hP : ClassicalProvable L P) : ClassicalProvable L R :=
  ClassicalProvable.liftIPL h fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]; exact hP

private lemma liftIPL₂ {P Q R : Form Atm} (h : IPLProves {P, Q} R)
    (hP : ClassicalProvable L P) (hQ : ClassicalProvable L Q) : ClassicalProvable L R :=
  ClassicalProvable.liftIPL h fun _ hm ↦ by
    rcases Set.mem_insert_iff.mp hm with rfl | hm'
    · exact hP
    · rw [Set.mem_singleton_iff.mp hm']; exact hQ

private lemma cl_and_mono {A B C D : Form Atm} (h₁ : ClassicalProvable L (A.imp C))
    (h₂ : ClassicalProvable L (B.imp D)) : ClassicalProvable L ((A.and B).imp (C.and D)) :=
  liftIPL₂ (IPLProves.and_mono (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) h₁ h₂

private lemma cl_or_mono {A B C D : Form Atm} (h₁ : ClassicalProvable L (A.imp C))
    (h₂ : ClassicalProvable L (B.imp D)) : ClassicalProvable L ((A.or B).imp (C.or D)) :=
  liftIPL₂ (IPLProves.or_mono (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) h₁ h₂

private lemma cl_imp_and {A B C : Form Atm} (h₁ : ClassicalProvable L (A.imp B))
    (h₂ : ClassicalProvable L (A.imp C)) : ClassicalProvable L (A.imp (B.and C)) :=
  liftIPL₂ (IPLProves.imp_and_iff.mpr ⟨.hyp (Set.mem_insert _ _),
    .hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) h₁ h₂

private lemma cl_or_imp {A B C : Form Atm} (h₁ : ClassicalProvable L (A.imp C))
    (h₂ : ClassicalProvable L (B.imp C)) : ClassicalProvable L ((A.or B).imp C) :=
  .mp (.mp (.axD3 A B C) h₁) h₂

private lemma cl_conj_mem {Γ : Multiset (Form Atm)} {A : Form Atm} (h : A ∈ Γ) :
    ClassicalProvable L ((conjMultiset Γ).imp A) :=
  ClassicalProvable.of_ipl (IPLProves.conjMultiset_mem h)

private lemma cl_disj_mem {Δ : Multiset (Form Atm)} {A : Form Atm} (h : A ∈ Δ) :
    ClassicalProvable L (A.imp (disjMultiset Δ)) :=
  ClassicalProvable.of_ipl (IPLProves.disjMultiset_mem h)

private lemma cl_conj_cons_imp (A : Form Atm) (Γ : Multiset (Form Atm)) :
    ClassicalProvable L ((conjMultiset (A ::ₘ Γ)).imp (A.and (conjMultiset Γ))) :=
  ClassicalProvable.of_ipl (IPLProves.conjMultiset_cons A Γ).biimp_elim_left

private lemma cl_imp_conj_cons (A : Form Atm) (Γ : Multiset (Form Atm)) :
    ClassicalProvable L ((A.and (conjMultiset Γ)).imp (conjMultiset (A ::ₘ Γ))) :=
  ClassicalProvable.of_ipl (IPLProves.conjMultiset_cons A Γ).biimp_elim_right

private lemma cl_disj_cons_imp (A : Form Atm) (Δ : Multiset (Form Atm)) :
    ClassicalProvable L ((disjMultiset (A ::ₘ Δ)).imp (A.or (disjMultiset Δ))) :=
  ClassicalProvable.of_ipl (IPLProves.disjMultiset_cons A Δ).biimp_elim_left

private lemma cl_imp_disj_cons (A : Form Atm) (Δ : Multiset (Form Atm)) :
    ClassicalProvable L ((A.or (disjMultiset Δ)).imp (disjMultiset (A ::ₘ Δ))) :=
  ClassicalProvable.of_ipl (IPLProves.disjMultiset_cons A Δ).biimp_elim_right

private lemma cl_conj_add_left (Γ₁ Γ₂ : Multiset (Form Atm)) :
    ClassicalProvable L ((conjMultiset (Γ₁ + Γ₂)).imp (conjMultiset Γ₁)) :=
  cl_imp_trans (ClassicalProvable.of_ipl (IPLProves.conjMultiset_add Γ₁ Γ₂).biimp_elim_left)
    (.axC1 _ _)

private lemma cl_disj_add_left (Δ₁ Δ₂ : Multiset (Form Atm)) :
    ClassicalProvable L ((disjMultiset Δ₁).imp (disjMultiset (Δ₁ + Δ₂))) :=
  cl_imp_trans (.axD1 _ _)
    (ClassicalProvable.of_ipl (IPLProves.disjMultiset_add Δ₁ Δ₂).biimp_elim_right)

private lemma cl_cons_imp_to_imp {A : Form Atm} {Γ : Multiset (Form Atm)} {B : Form Atm}
    (h : ClassicalProvable L ((conjMultiset (A ::ₘ Γ)).imp B)) :
    ClassicalProvable L ((conjMultiset Γ).imp (A.imp B)) :=
  liftIPL₁ (IPLProves.and_imp_iff.mp (.hyp (Set.mem_singleton _)))
    (cl_imp_trans (ClassicalProvable.of_ipl (IPLProves.and_comm _ _))
      (cl_imp_trans (cl_imp_conj_cons A Γ) h))

private lemma cl_conj_pair (A B : Form Atm) :
    ClassicalProvable L ((A.and B).imp (conjMultiset {A, B})) := by
  rw [Multiset.insert_eq_cons]
  exact cl_imp_trans
    (cl_and_mono (cl_imp_refl A) (by rw [conjMultiset_singleton]; exact cl_imp_refl B))
    (cl_imp_conj_cons A {B})

private lemma cl_disj_pair (A B : Form Atm) :
    ClassicalProvable L ((disjMultiset {A, B}).imp (A.or B)) := by
  rw [Multiset.insert_eq_cons]
  exact cl_imp_trans (cl_disj_cons_imp A {B})
    (cl_or_mono (cl_imp_refl A) (by rw [disjMultiset_singleton]; exact cl_imp_refl B))

private lemma cl_impL_step {A B : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (h₁ : ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (A ::ₘ Δ))))
    (h₂ : ClassicalProvable L ((conjMultiset (B ::ₘ Γ)).imp (disjMultiset Δ))) :
    ClassicalProvable L ((conjMultiset (A.imp B ::ₘ Γ)).imp (disjMultiset Δ)) := by
  have h₁' := cl_imp_trans h₁ (cl_disj_cons_imp A Δ)
  have h₂' := cl_imp_trans (cl_imp_conj_cons B Γ) h₂
  refine cl_imp_trans (cl_conj_cons_imp (A.imp B) Γ) (liftIPL₂ ?_ h₁' h₂')
  let S : Set (Form Atm) :=
    insert ((A.imp B).and (conjMultiset Γ))
      {(conjMultiset Γ).imp (A.or (disjMultiset Δ)), (B.and (conjMultiset Γ)).imp (disjMultiset Δ)}
  rw [← IPLProves.deduction]
  have hX : IPLProves S ((A.imp B).and (conjMultiset Γ)) := .hyp (Set.mem_insert _ _)
  have hG : IPLProves S (conjMultiset Γ) := IPLProves.and_elim_right hX
  have hOr : IPLProves S (A.or (disjMultiset Δ)) :=
    .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hG
  have hCaseA : IPLProves S (A.imp (disjMultiset Δ)) := by
    rw [← IPLProves.deduction]
    have hAB := IPLProves.and_elim_left (IPLProves.mono (Set.subset_insert A S) hX)
    have hG' := IPLProves.mono (Set.subset_insert A S) hG
    have hRule : IPLProves (insert A S) ((B.and (conjMultiset Γ)).imp (disjMultiset Δ)) :=
      .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    exact .mp hRule (IPLProves.and_intro (.mp hAB (.hyp (Set.mem_insert _ _))) hG')
  exact IPLProves.or_elim hCaseA (IPLProves.imp_refl _) hOr

private lemma cpl_imp_or_to_imp_or (A B D : Form Atm) :
    CPLProves ∅ ((A.imp (B.or D)).imp ((A.imp B).or D)) := by
  rw [cplProves_def, ← IPLProves.deduction]
  let S : Set (Form Atm) := insert (A.imp (B.or D)) (∅ ∪ emSet Atm)
  have hMain : IPLProves S (A.imp (B.or D)) := .hyp (Set.mem_insert _ _)
  have hEm : IPLProves S (A.or A.neg) :=
    IPLProves.mono (Set.subset_insert _ _) (CPLProves.em A)
  refine IPLProves.or_elim ?_ ?_ hEm
  · rw [← IPLProves.deduction]
    have hBD : IPLProves (insert A S) (B.or D) :=
      .mp (IPLProves.mono (Set.subset_insert _ _) hMain) (.hyp (Set.mem_insert _ _))
    exact IPLProves.or_elim
      (IPLProves.imp_trans (.axI1 B A) (.axD1 (A.imp B) D)) (.axD2 (A.imp B) D) hBD
  · rw [← IPLProves.deduction]
    have hAB : IPLProves (insert A.neg S) (A.imp B) := by
      rw [← IPLProves.deduction]
      have hnA : IPLProves (insert A (insert A.neg S)) (A.imp .bot) := by
        rw [← Form.neg_def]
        exact .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      exact IPLProves.ex_falso (.mp hnA (.hyp (Set.mem_insert _ _))) B
    exact .mp (.axD1 (A.imp B) D) hAB

private lemma cl_impR_step {A B : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (h : ClassicalProvable L ((conjMultiset (A ::ₘ Γ)).imp (disjMultiset (B ::ₘ Δ)))) :
    ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (A.imp B ::ₘ Δ))) :=
  cl_imp_trans (cl_cons_imp_to_imp (cl_imp_trans h (cl_disj_cons_imp B Δ)))
    (cl_imp_trans (ClassicalProvable.of_cpl (cpl_imp_or_to_imp_or A B (disjMultiset Δ)))
      (cl_imp_disj_cons (A.imp B) Δ))

private lemma cl_andR_step {A B : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (h₁ : ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (A ::ₘ Δ))))
    (h₂ : ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (B ::ₘ Δ)))) :
    ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (A.and B ::ₘ Δ))) := by
  have hDist : IPLProves (∅ : Set (Form Atm))
      (((A.or (disjMultiset Δ)).and (B.or (disjMultiset Δ))).imp
        ((A.and B).or (disjMultiset Δ))) := by
    rw [← IPLProves.deduction]
    let S : Set (Form Atm) := insert ((A.or (disjMultiset Δ)).and (B.or (disjMultiset Δ))) ∅
    have hX : IPLProves S _ := .hyp (Set.mem_insert _ _)
    refine IPLProves.or_elim ?_ (.axD2 _ _) (IPLProves.and_elim_left hX)
    rw [← IPLProves.deduction]
    have hBOr := IPLProves.and_elim_right (IPLProves.mono (Set.subset_insert A S) hX)
    refine IPLProves.or_elim ?_ (.axD2 _ _) hBOr
    rw [← IPLProves.deduction]
    exact .mp (.axD1 _ _) (IPLProves.and_intro
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))
  exact cl_imp_trans
    (cl_imp_and (cl_imp_trans h₁ (cl_disj_cons_imp A Δ))
      (cl_imp_trans h₂ (cl_disj_cons_imp B Δ)))
    (cl_imp_trans (ClassicalProvable.of_ipl hDist) (cl_imp_disj_cons (A.and B) Δ))

private lemma cl_andL_step {A B : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (h : ClassicalProvable L ((conjMultiset (A ::ₘ B ::ₘ Γ)).imp (disjMultiset Δ))) :
    ClassicalProvable L ((conjMultiset (A.and B ::ₘ Γ)).imp (disjMultiset Δ)) := by
  have hAssoc : ClassicalProvable L
      (((A.and B).and (conjMultiset Γ)).imp (A.and (B.and (conjMultiset Γ)))) :=
    ClassicalProvable.of_ipl (by
      rw [← IPLProves.deduction]
      have hX := IPLProves.hyp (Set.mem_insert ((A.and B).and (conjMultiset Γ)) ∅)
      exact IPLProves.and_intro (IPLProves.and_elim_left (IPLProves.and_elim_left hX))
        (IPLProves.and_intro (IPLProves.and_elim_right (IPLProves.and_elim_left hX))
          (IPLProves.and_elim_right hX)))
  exact cl_imp_trans (cl_conj_cons_imp (A.and B) Γ)
    (cl_imp_trans hAssoc
      (cl_imp_trans (cl_and_mono (cl_imp_refl A) (cl_imp_conj_cons B Γ))
        (cl_imp_trans (cl_imp_conj_cons A (B ::ₘ Γ)) h)))

private lemma cl_orR_step {A B : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (h : ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (A ::ₘ B ::ₘ Δ)))) :
    ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset (A.or B ::ₘ Δ))) := by
  have hAssoc : ClassicalProvable L
      ((A.or (B.or (disjMultiset Δ))).imp ((A.or B).or (disjMultiset Δ))) :=
    ClassicalProvable.of_ipl (IPLProves.or_imp_iff.mpr
      ⟨IPLProves.imp_trans (.axD1 A B) (.axD1 _ _),
       IPLProves.or_imp_iff.mpr ⟨IPLProves.imp_trans (.axD2 A B) (.axD1 _ _), .axD2 _ _⟩⟩)
  exact cl_imp_trans h
    (cl_imp_trans (cl_disj_cons_imp A (B ::ₘ Δ))
      (cl_imp_trans (cl_or_mono (cl_imp_refl A) (cl_disj_cons_imp B Δ))
        (cl_imp_trans hAssoc (cl_imp_disj_cons (A.or B) Δ))))

private lemma cl_orL_step {A B : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (h₁ : ClassicalProvable L ((conjMultiset (A ::ₘ Γ)).imp (disjMultiset Δ)))
    (h₂ : ClassicalProvable L ((conjMultiset (B ::ₘ Γ)).imp (disjMultiset Δ))) :
    ClassicalProvable L ((conjMultiset (A.or B ::ₘ Γ)).imp (disjMultiset Δ)) := by
  have hTaut : IPLProves {(A.and (conjMultiset Γ)).imp (disjMultiset Δ),
      (B.and (conjMultiset Γ)).imp (disjMultiset Δ)}
      (((A.or B).and (conjMultiset Γ)).imp (disjMultiset Δ)) := by
    rw [← IPLProves.deduction]
    let S : Set (Form Atm) := insert ((A.or B).and (conjMultiset Γ))
      {(A.and (conjMultiset Γ)).imp (disjMultiset Δ),
       (B.and (conjMultiset Γ)).imp (disjMultiset Δ)}
    have hX : IPLProves S ((A.or B).and (conjMultiset Γ)) := .hyp (Set.mem_insert _ _)
    have hAC : IPLProves S (A.imp (disjMultiset Δ)) := by
      rw [← IPLProves.deduction]
      have hRule : IPLProves (insert A S) ((A.and (conjMultiset Γ)).imp (disjMultiset Δ)) :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      exact .mp hRule (IPLProves.and_intro (.hyp (Set.mem_insert _ _))
        (IPLProves.and_elim_right (IPLProves.mono (Set.subset_insert _ _) hX)))
    have hBC : IPLProves S (B.imp (disjMultiset Δ)) := by
      rw [← IPLProves.deduction]
      have hRule : IPLProves (insert B S) ((B.and (conjMultiset Γ)).imp (disjMultiset Δ)) :=
        .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      exact .mp hRule (IPLProves.and_intro (.hyp (Set.mem_insert _ _))
        (IPLProves.and_elim_right (IPLProves.mono (Set.subset_insert _ _) hX)))
    exact IPLProves.or_elim hAC hBC (IPLProves.and_elim_left hX)
  exact cl_imp_trans (cl_conj_cons_imp (A.or B) Γ)
    (liftIPL₂ hTaut (cl_imp_trans (cl_imp_conj_cons A Γ) h₁)
      (cl_imp_trans (cl_imp_conj_cons B Γ) h₂))

private lemma cDia_multiset (hC : L.hasC = true) {Δ : Multiset (Form Atm)} (hΔ : Δ ≠ 0) :
    ClassicalProvable L ((Form.dia (disjMultiset Δ)).imp (disjMultiset (diaMultiset Δ))) := by
  induction Δ using Multiset.induction_on with
  | empty => exact absurd rfl hΔ
  | @cons A Δ' ih =>
    by_cases hΔ' : Δ' = 0
    · subst hΔ'
      rw [diaMultiset_cons, diaMultiset_zero, Multiset.cons_zero, Multiset.cons_zero,
        disjMultiset_singleton, disjMultiset_singleton]
      exact cl_imp_refl (Form.dia A)
    · rw [diaMultiset_cons]
      exact cl_imp_trans (.monDia (cl_disj_cons_imp A Δ'))
        (cl_imp_trans (ClassicalProvable.axCDia hC A (disjMultiset Δ'))
          (cl_imp_trans (cl_or_mono (cl_imp_refl (Form.dia A)) (ih hΔ'))
            (cl_imp_disj_cons (Form.dia A) (diaMultiset Δ'))))

private lemma kBox_multiset (hC : L.hasC = true) (hN : L.hasN = true)
    (Γ : Multiset (Form Atm)) :
    ClassicalProvable L ((conjMultiset (boxMultiset Γ)).imp (Form.box (conjMultiset Γ))) := by
  by_cases hΓ : Γ = 0
  · subst hΓ
    rw [boxMultiset_zero, conjMultiset_zero]
    exact .mp (.axI1 _ _) (.axNBox hN)
  · exact ClassicalProvable.cBox_multiset hC hΓ

private lemma kDia_multiset (hC : L.hasC = true) (hN : L.hasN = true)
    (Δ : Multiset (Form Atm)) :
    ClassicalProvable L ((Form.dia (disjMultiset Δ)).imp (disjMultiset (diaMultiset Δ))) := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    rw [diaMultiset_zero, disjMultiset_zero, ← Form.neg_def]
    exact ClassicalProvable.axNDia hN
  · exact cDia_multiset hC hΔ

private lemma box_or_imp_box_or_dia (hC : L.hasC = true) (A B : Form Atm) :
    ClassicalProvable L ((Form.box (A.or B)).imp ((Form.box A).or (Form.dia B))) := by
  have hOrNeg : IPLProves (∅ : Set (Form Atm)) ((A.or B).imp (A.neg.imp B)) := by
    refine IPLProves.or_imp_iff.mpr ⟨?_, .axI1 B A.neg⟩
    rw [Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction]
    exact IPLProves.ex_falso
      (.mp (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) B
  have hDia : ClassicalProvable L
      ((Form.box (A.or B)).imp ((Form.dia A.neg).imp (Form.dia B))) :=
    cl_imp_trans (.monBox (ClassicalProvable.of_ipl hOrNeg))
      (ClassicalProvable.axKDia hC A.neg B)
  refine liftIPL₂ ?_ hDia (ClassicalProvable.axDualOr A)
  rw [← IPLProves.deduction]
  let S : Set (Form Atm) := insert (Form.box (A.or B))
    {(Form.box (A.or B)).imp ((Form.dia A.neg).imp (Form.dia B)),
     (Form.box A).or (Form.dia A.neg)}
  have hStep : IPLProves S ((Form.dia A.neg).imp (Form.dia B)) :=
    .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _))
  have hDual : IPLProves S ((Form.box A).or (Form.dia A.neg)) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact IPLProves.or_elim (.axD1 _ _) (IPLProves.imp_trans hStep (.axD2 _ _)) hDual

private lemma dia_and_cBox_multiset (hC : L.hasC = true) (A : Form Atm)
    (Γ : Multiset (Form Atm)) :
    ClassicalProvable L
      (((Form.dia A).and (conjMultiset (boxMultiset Γ))).imp
        (Form.dia (conjMultiset (A ::ₘ Γ)))) := by
  by_cases hΓ : Γ = 0
  · subst hΓ
    rw [Multiset.cons_zero, conjMultiset_singleton]
    exact .axC1 _ _
  · have hImp : ClassicalProvable L
        ((conjMultiset Γ).imp (A.imp (conjMultiset (A ::ₘ Γ)))) :=
      cl_cons_imp_to_imp (cl_imp_refl (conjMultiset (A ::ₘ Γ)))
    have hDiaImp : ClassicalProvable L
        ((conjMultiset (boxMultiset Γ)).imp
          ((Form.dia A).imp (Form.dia (conjMultiset (A ::ₘ Γ))))) :=
      cl_imp_trans (ClassicalProvable.cBox_multiset hC hΓ)
        (cl_imp_trans (.monBox hImp) (ClassicalProvable.axKDia hC A (conjMultiset (A ::ₘ Γ))))
    exact cl_imp_trans (ClassicalProvable.of_ipl (IPLProves.and_comm _ _))
      (liftIPL₁ (IPLProves.and_imp_iff.mpr (.hyp (Set.mem_singleton _))) hDiaImp)

private lemma hasEffectiveP_of_hasRuleP {L : ModalSystem} (hp : L.hasRuleP = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd hp (by decide) | decide

private lemma hasEffectiveP_of_hasD {L : ModalSystem} (hd : L.hasD = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd hd (by decide) | decide

private lemma cl_two_mem_neg_imp {X Y : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (hX : X ∈ Γ) (hY : Y ∈ Γ) (h : ClassicalProvable L (X.and Y).neg) :
    ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset Δ)) :=
  cl_imp_trans (cl_imp_and (cl_conj_mem hX) (cl_conj_mem hY))
    (cl_imp_trans h (.axEFQ (disjMultiset Δ)))

private lemma cl_imp_two_mem {X Y : Form Atm} {Γ Δ : Multiset (Form Atm)}
    (hX : X ∈ Δ) (hY : Y ∈ Δ) (h : ClassicalProvable L (X.or Y)) :
    ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset Δ)) :=
  .mp (.axI1 _ _) (.mp (cl_or_imp (cl_disj_mem hX) (cl_disj_mem hY)) h)

private lemma classicalProvable_of_cSeqDeriv {Γ Δ : Multiset (Form Atm)}
    (d : CSeqDeriv L Γ Δ) :
    ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset Δ)) := by
  induction d with
  | init Γ Δ p =>
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self (.var p) Γ))
      (cl_disj_mem (Multiset.mem_cons_self (.var p) Δ))
  | botL Γ Δ =>
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self .bot Γ)) (.axEFQ _)
  | impL _ _ ih₁ ih₂ => exact cl_impL_step ih₁ ih₂
  | impR _ ih => exact cl_impR_step ih
  | andR _ _ ih₁ ih₂ => exact cl_andR_step ih₁ ih₂
  | andL _ ih => exact cl_andL_step ih
  | orR _ ih => exact cl_orR_step ih
  | orL _ _ ih₁ ih₂ => exact cl_orL_step ih₁ ih₂
  | mBox _ Γ' Δ' _ ih =>
    rw [conjMultiset_singleton, disjMultiset_singleton] at ih
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self _ Γ'))
      (cl_imp_trans (.monBox ih) (cl_disj_mem (Multiset.mem_cons_self _ Δ')))
  | mDia _ Γ' Δ' _ ih =>
    rw [conjMultiset_singleton, disjMultiset_singleton] at ih
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self _ Γ'))
      (cl_imp_trans (.monDia ih) (cl_disj_mem (Multiset.mem_cons_self _ Δ')))
  | @dualAndM _ Γ' Δ' A B _ ih =>
    have hNeg : ClassicalProvable L (A.and B).neg :=
      cl_imp_trans (cl_conj_pair A B) (by simpa [disjMultiset_zero] using ih)
    exact cl_two_mem_neg_imp (by simp) (by simp) (ClassicalProvable.rdualAnd hNeg)
  | @dualOrM _ Γ' Δ' A B _ ih =>
    have hOr : ClassicalProvable L (A.or B) :=
      .mp (cl_imp_trans (by simpa [conjMultiset_zero] using ih) (cl_disj_pair A B))
        (ClassicalProvable.of_ipl IPLProves.top)
    exact cl_imp_two_mem (by simp) (by simp) (ClassicalProvable.rdualOr hOr)
  | @cBox hc _ Γ₀ Γ' Δ₀ Δ' A B _ ih =>
    rw [← Multiset.cons_add, ← boxMultiset_cons, ← Multiset.cons_add]
    by_cases hΔ₀ : Δ₀ = 0
    · subst hΔ₀
      rw [Multiset.cons_zero, disjMultiset_singleton] at ih
      exact cl_imp_trans (cl_conj_add_left _ Γ')
        (cl_imp_trans (ClassicalProvable.cBox_multiset hc Multiset.cons_ne_zero)
          (cl_imp_trans (.monBox ih) (cl_disj_mem (by simp))))
    · have hStep : ClassicalProvable L
          ((Form.box (conjMultiset (A ::ₘ Γ₀))).imp
            (disjMultiset (.box B ::ₘ diaMultiset Δ₀))) :=
        cl_imp_trans (.monBox (cl_imp_trans ih (cl_disj_cons_imp B Δ₀)))
          (cl_imp_trans (box_or_imp_box_or_dia hc B (disjMultiset Δ₀))
            (cl_imp_trans (cl_or_mono (cl_imp_refl _) (cDia_multiset hc hΔ₀))
              (cl_imp_disj_cons (.box B) (diaMultiset Δ₀))))
      exact cl_imp_trans (cl_conj_add_left _ Γ')
        (cl_imp_trans (ClassicalProvable.cBox_multiset hc Multiset.cons_ne_zero)
          (cl_imp_trans hStep (cl_disj_add_left _ Δ')))
  | @cDia hc _ Γ₀ Γ' Δ₀ Δ' A B _ ih =>
    have hL : ClassicalProvable L
        ((conjMultiset (.dia A ::ₘ (boxMultiset Γ₀ + Γ'))).imp
          (Form.dia (conjMultiset (A ::ₘ Γ₀)))) :=
      cl_imp_trans (cl_conj_cons_imp (.dia A) (boxMultiset Γ₀ + Γ'))
        (cl_imp_trans (cl_and_mono (cl_imp_refl _) (cl_conj_add_left (boxMultiset Γ₀) Γ'))
          (dia_and_cBox_multiset hc A Γ₀))
    have hR : ClassicalProvable L
        ((Form.dia (disjMultiset (B ::ₘ Δ₀))).imp
          (disjMultiset (.dia B ::ₘ (diaMultiset Δ₀ + Δ')))) := by
      rw [← Multiset.cons_add, ← diaMultiset_cons]
      exact cl_imp_trans (cDia_multiset hc Multiset.cons_ne_zero) (cl_disj_add_left _ Δ')
    exact cl_imp_trans hL (cl_imp_trans (.monDia ih) hR)
  | @dualAndC hc _ Γ₀ Γ' Δ' A B _ ih =>
    have hih : ClassicalProvable L ((conjMultiset (B ::ₘ A ::ₘ Γ₀)).imp .bot) := by
      rw [Multiset.cons_swap]; exact by simpa [disjMultiset_zero] using ih
    have hBoxNegB : ClassicalProvable L
        ((conjMultiset (boxMultiset (A ::ₘ Γ₀))).imp (Form.box B.neg)) :=
      cl_imp_trans (ClassicalProvable.cBox_multiset hc Multiset.cons_ne_zero)
        (.monBox (cl_cons_imp_to_imp hih))
    have hDiaImpNeg : ClassicalProvable L ((Form.dia B).imp (Form.box B.neg).neg) :=
      liftIPL₁ (IPLProves.biimp_elim_left (.hyp (Set.mem_singleton _)))
        (ClassicalProvable.axDualDia B)
    have hBot : ClassicalProvable L
        (((Form.dia B).and (conjMultiset (boxMultiset (A ::ₘ Γ₀)))).imp .bot) :=
      cl_imp_trans (cl_and_mono hDiaImpNeg hBoxNegB)
        (ClassicalProvable.of_ipl
          (IPLProves.and_imp_iff.mpr (IPLProves.imp_refl (Form.box B.neg).neg)))
    rw [Multiset.cons_swap (Form.box A) (Form.dia B), ← Multiset.cons_add (Form.box A),
      ← boxMultiset_cons]
    exact cl_imp_trans (cl_conj_cons_imp (.dia B) _)
      (cl_imp_trans (cl_and_mono (cl_imp_refl _) (cl_conj_add_left _ Γ'))
        (cl_imp_trans hBot (.axEFQ _)))
  | @dualOrC hc _ Γ' Δ₀ Δ' A B _ ih =>
    have hOr0 : ClassicalProvable L (A.or (disjMultiset (B ::ₘ Δ₀))) :=
      .mp (cl_imp_trans (by simpa [conjMultiset_zero] using ih) (cl_disj_cons_imp A (B ::ₘ Δ₀)))
        (ClassicalProvable.of_ipl IPLProves.top)
    have hDual : ClassicalProvable L
        ((Form.box A).or (Form.dia (disjMultiset (B ::ₘ Δ₀)))) :=
      ClassicalProvable.rdualOr hOr0
    have hStep : ClassicalProvable L
        (((Form.box A).or (Form.dia (disjMultiset (B ::ₘ Δ₀)))).imp
          (disjMultiset (.box A ::ₘ .dia B ::ₘ (diaMultiset Δ₀ + Δ')))) := by
      rw [← Multiset.cons_add (Form.dia B), ← Multiset.cons_add (Form.box A), ← diaMultiset_cons]
      exact cl_imp_trans (cl_or_mono (cl_imp_refl _) (cDia_multiset hc Multiset.cons_ne_zero))
        (cl_imp_trans (cl_imp_disj_cons (.box A) _) (cl_disj_add_left _ Δ'))
    exact .mp (.axI1 _ _) (.mp hStep hDual)
  | @kBox hc hn Γ₀ Γ' Δ₀ Δ' A _ ih =>
    rw [← Multiset.cons_add]
    exact cl_imp_trans (cl_conj_add_left (boxMultiset Γ₀) Γ')
      (cl_imp_trans (kBox_multiset hc hn Γ₀)
        (cl_imp_trans (.monBox (cl_imp_trans ih (cl_disj_cons_imp A Δ₀)))
          (cl_imp_trans (box_or_imp_box_or_dia hc A (disjMultiset Δ₀))
            (cl_imp_trans (cl_or_mono (cl_imp_refl _) (kDia_multiset hc hn Δ₀))
              (cl_imp_trans (cl_imp_disj_cons (.box A) (diaMultiset Δ₀))
                (cl_disj_add_left _ Δ'))))))
  | @kDia hc hn Γ₀ Γ' Δ₀ Δ' A _ ih =>
    exact cl_imp_trans (cl_conj_cons_imp (.dia A) (boxMultiset Γ₀ + Γ'))
      (cl_imp_trans (cl_and_mono (cl_imp_refl _) (cl_conj_add_left (boxMultiset Γ₀) Γ'))
        (cl_imp_trans (dia_and_cBox_multiset hc A Γ₀)
          (cl_imp_trans (.monDia ih)
            (cl_imp_trans (kDia_multiset hc hn Δ₀) (cl_disj_add_left (diaMultiset Δ₀) Δ')))))
  | nBox _ hn Γ' Δ' _ ih =>
    have hA : ClassicalProvable L _ :=
      .mp (by simpa [conjMultiset_zero, disjMultiset_singleton] using ih)
        (ClassicalProvable.of_ipl IPLProves.top)
    exact .mp (.axI1 _ _)
      (.mp (cl_disj_mem (Multiset.mem_cons_self (.box _) Δ')) (ClassicalProvable.nec hn hA))
  | nDia _ hn Γ' Δ' _ ih =>
    rw [conjMultiset_singleton, disjMultiset_zero] at ih
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self (.dia _) Γ'))
      (cl_imp_trans (.monDia ih) (cl_imp_trans (ClassicalProvable.axNDia hn) (.axEFQ _)))
  | pBox hp Γ' Δ' _ ih =>
    rw [conjMultiset_singleton, disjMultiset_zero] at ih
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self (.box _) Γ'))
      (cl_imp_trans (.monBox ih)
        (cl_imp_trans (ClassicalProvable.axPBox_of_hasEffectiveP (hasEffectiveP_of_hasRuleP hp))
          (.axEFQ _)))
  | pDia hp Γ' Δ' _ ih =>
    rw [conjMultiset_zero, disjMultiset_singleton] at ih
    have hDia : ClassicalProvable L (Form.dia _) :=
      .mp (.monDia ih) (ClassicalProvable.axPDia (hasEffectiveP_of_hasRuleP hp))
    exact .mp (.axI1 _ _) (.mp (cl_disj_mem (Multiset.mem_cons_self _ Δ')) hDia)
  | dRule _ hd Γ' Δ' _ ih =>
    rw [conjMultiset_singleton, disjMultiset_singleton] at ih
    exact cl_imp_trans (cl_conj_mem (Multiset.mem_cons_self (.box _) Γ'))
      (cl_imp_trans (.monBox ih)
        (cl_imp_trans (.axD hd _) (cl_disj_mem (Multiset.mem_cons_self (.dia _) Δ'))))
  | @dBox _ hd Γ' Δ' A B _ ih =>
    have hNeg : ClassicalProvable L (A.and B).neg :=
      cl_imp_trans (cl_conj_pair A B) (by simpa [disjMultiset_zero] using ih)
    have hNegBox : ClassicalProvable L ((Form.box A).and (Form.box B)).neg :=
      cl_imp_trans (cl_and_mono (cl_imp_refl _) (.axD hd B)) (ClassicalProvable.rdualAnd hNeg)
    exact cl_two_mem_neg_imp (by simp) (by simp) hNegBox
  | @dDia _ hd Γ' Δ' A B _ ih =>
    have hOr : ClassicalProvable L (A.or B) :=
      .mp (cl_imp_trans (by simpa [conjMultiset_zero] using ih) (cl_disj_pair A B))
        (ClassicalProvable.of_ipl IPLProves.top)
    have hOrDia : ClassicalProvable L ((Form.dia A).or (Form.dia B)) :=
      .mp (cl_or_mono (.axD hd A) (cl_imp_refl _)) (ClassicalProvable.rdualOr hOr)
    exact cl_imp_two_mem (by simp) (by simp) hOrDia
  | cdRule hc hd Γ₀ Γ' Δ₀ Δ' _ ih =>
    by_cases hΓ₀ : Γ₀ = 0
    · subst hΓ₀
      by_cases hΔ₀ : Δ₀ = 0
      · subst hΔ₀
        have hBot : ClassicalProvable L .bot :=
          .mp (by simpa [conjMultiset_zero, disjMultiset_zero] using ih)
            (ClassicalProvable.of_ipl IPLProves.top)
        exact .mp (.axI1 _ _) (.mp (.axEFQ _) hBot)
      · rw [conjMultiset_zero] at ih
        have hDia : ClassicalProvable L (disjMultiset (diaMultiset Δ₀ + Δ')) :=
          .mp (cl_imp_trans (cDia_multiset hc hΔ₀) (cl_disj_add_left _ Δ'))
            (.mp (.monDia ih) (ClassicalProvable.axPDia (hasEffectiveP_of_hasD hd)))
        exact .mp (.axI1 _ _) hDia
    · by_cases hΔ₀ : Δ₀ = 0
      · subst hΔ₀
        rw [disjMultiset_zero] at ih
        exact cl_imp_trans (cl_conj_add_left (boxMultiset Γ₀) Γ')
          (cl_imp_trans (ClassicalProvable.cBox_multiset hc hΓ₀)
            (cl_imp_trans (.monBox ih)
              (cl_imp_trans (ClassicalProvable.axPBox_of_hasEffectiveP (hasEffectiveP_of_hasD hd))
                (.axEFQ _))))
      · exact cl_imp_trans (cl_conj_add_left (boxMultiset Γ₀) Γ')
          (cl_imp_trans (ClassicalProvable.cBox_multiset hc hΓ₀)
            (cl_imp_trans (.monBox ih)
              (cl_imp_trans (.axD hd _)
                (cl_imp_trans (cDia_multiset hc hΔ₀) (cl_disj_add_left _ Δ')))))
  | @tBox ht Γ₀ Δ₀ A _ ih =>
    have hStep : ClassicalProvable L (((Form.box A).and (conjMultiset Γ₀)).imp
        ((Form.box A).and (A.and (conjMultiset Γ₀)))) :=
      cl_imp_and (.axC1 _ _)
        (cl_imp_and (cl_imp_trans (.axC1 _ _) (.axTBox ht A)) (.axC2 _ _))
    exact cl_imp_trans (cl_conj_cons_imp (Form.box A) Γ₀)
      (cl_imp_trans hStep
        (cl_imp_trans (cl_and_mono (cl_imp_refl _) (cl_imp_conj_cons A Γ₀))
          (cl_imp_trans (cl_imp_conj_cons (Form.box A) (A ::ₘ Γ₀)) ih)))
  | @tDia ht Γ₀ Δ₀ A _ ih =>
    have hStep : ClassicalProvable L (((Form.dia A).or (A.or (disjMultiset Δ₀))).imp
        ((Form.dia A).or (disjMultiset Δ₀))) :=
      cl_or_imp (.axD1 _ _)
        (cl_or_imp (cl_imp_trans (ClassicalProvable.axTDia ht A) (.axD1 _ _)) (.axD2 _ _))
    exact cl_imp_trans ih
      (cl_imp_trans (cl_disj_cons_imp (Form.dia A) (A ::ₘ Δ₀))
        (cl_imp_trans (cl_or_mono (cl_imp_refl _) (cl_disj_cons_imp A Δ₀))
          (cl_imp_trans hStep (cl_imp_disj_cons (Form.dia A) Δ₀))))

end SequentToHilbert

/-! ### Main Equivalence Theorems -/

section MainEquivalence

variable {Atm : Type u} {L : ModalSystem}

/-- Equivalence between classical G3 sequent provability `G_L ⊢ Γ ⇒ Δ` and Hilbert provability
`L ⊢ ⋀Γ → ⋁Δ` across all fourteen classical modal logics. -/
theorem cSeqProvable_iff_conjMultiset_imp_disjMultiset {Γ Δ : Multiset (Form Atm)} :
    CSeqProvable L Γ Δ ↔ ClassicalProvable L ((conjMultiset Γ).imp (disjMultiset Δ)) :=
  ⟨fun ⟨d⟩ ↦ classicalProvable_of_cSeqDeriv d,
   cSeqProvable_of_classical_conjMultiset_imp_disjMultiset⟩

/-- Equivalence between classical G3 sequent provability `G_L ⊢ Γ ⇒ Δ` and Hilbert provability
of the sequent formula `cSeqFormula Γ Δ`. -/
theorem cSeqProvable_iff_classicalProvable {Γ Δ : Multiset (Form Atm)} :
    CSeqProvable L Γ Δ ↔ ClassicalProvable L (cSeqFormula Γ Δ) := by
  have hBi :
      ClassicalProvable L ((cSeqFormula Γ Δ).biimp ((conjMultiset Γ).imp (disjMultiset Δ))) :=
    ClassicalProvable.of_ipl (IPLProves.cSeqFormula_biimp_conjMultiset_imp Γ Δ)
  refine cSeqProvable_iff_conjMultiset_imp_disjMultiset.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact .mp (.mp (.axC2 _ _) hBi) h
  · exact .mp (.mp (.axC1 _ _) hBi) h

/-- Equivalence between `G_L ⊢ 0 ⇒ {A}` and `L ⊢ A`. -/
theorem cSeqProvable_nil_singleton_iff {A : Form Atm} :
    CSeqProvable L 0 {A} ↔ ClassicalProvable L A := by
  rw [cSeqProvable_iff_classicalProvable, cSeqFormula_zero, disjMultiset_singleton]

/-- Equivalence between `G_L ⊢ {A} ⇒ {B}` and `L ⊢ A → B`. -/
theorem cSeqProvable_singleton_singleton_iff {A B : Form Atm} :
    CSeqProvable L {A} {B} ↔ ClassicalProvable L (A.imp B) := by
  rw [cSeqProvable_iff_classicalProvable, cSeqFormula_singleton]

end MainEquivalence

end Papers.arxiv_2210_09937
